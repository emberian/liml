//! The console: a 1024 by 768 window showing video memory, the host's keyboard and pointer
//! as input events, and the mixer on the host's audio output. Nothing here decides what is
//! on the screen: the window shows `Vram` and forwards what the person does.

mod keys;

use cpal::traits::{DeviceTrait, HostTrait, StreamTrait};
use g3_core::events as ev;
use g3_core::video::{H, W};
use g3_host::machine::Shared;
use std::num::NonZeroU32;
use std::rc::Rc;
use std::sync::Arc;
use std::time::{Duration, Instant};
use winit::application::ApplicationHandler;
use winit::dpi::LogicalSize;
use winit::event::{ElementState, MouseButton, MouseScrollDelta, WindowEvent};
use winit::event_loop::{ActiveEventLoop, ControlFlow, EventLoop};
use winit::keyboard::{ModifiersState, PhysicalKey};
use winit::window::{Window, WindowId};

struct App {
    sh: Arc<Shared>,
    title: String,
    window: Option<Rc<Window>>,
    surface: Option<softbuffer::Surface<Rc<Window>, Rc<Window>>>,
    mods: u8,
    pos: (i32, i32),
    next: Instant,
    shown: (u64, (i32, i32)),
    frame: Vec<u32>,
    audio: Audio,
}

impl App {
    fn present(&mut self) {
        let (Some(w), Some(s)) = (&self.window, &mut self.surface) else { return };
        let size = w.inner_size();
        let (Some(pw), Some(ph)) = (NonZeroU32::new(size.width), NonZeroU32::new(size.height)) else { return };
        if s.resize(pw, ph).is_err() {
            return;
        }
        {
            let st = self.sh.st.lock().unwrap();
            st.vram.present(st.mouse.0, st.mouse.1, &mut self.frame);
            self.shown = (st.vram.generation, st.mouse);
            w.set_cursor_visible(st.vram.cursor.is_none());
        }
        let Ok(mut buf) = s.buffer_mut() else { return };
        let (pw, ph) = (size.width as usize, size.height as usize);
        if (pw, ph) == (W, H) {
            buf.copy_from_slice(&self.frame);
        } else {
            // a host display with more pixels than the machine: each machine pixel is repeated
            let xs: Vec<usize> = (0..pw).map(|x| x * W / pw).collect();
            for (y, row) in buf.chunks_exact_mut(pw).enumerate() {
                let src = &self.frame[(y * H / ph) * W..][..W];
                for (d, &x) in row.iter_mut().zip(&xs) {
                    *d = src[x];
                }
            }
        }
        let _ = buf.present();
    }
}

impl ApplicationHandler for App {
    fn resumed(&mut self, el: &ActiveEventLoop) {
        if self.window.is_some() {
            return;
        }
        let attrs = Window::default_attributes()
            .with_title(&self.title)
            .with_inner_size(LogicalSize::new(W as f64, H as f64))
            .with_resizable(false);
        let w = Rc::new(el.create_window(attrs).expect("the host gave no window"));
        let ctx = softbuffer::Context::new(w.clone()).expect("the host gave no display");
        self.surface = Some(softbuffer::Surface::new(&ctx, w.clone()).expect("the host gave no surface"));
        self.window = Some(w);
        self.present();
    }

    fn window_event(&mut self, _el: &ActiveEventLoop, _id: WindowId, event: WindowEvent) {
        let Some(w) = self.window.clone() else { return };
        match event {
            WindowEvent::CloseRequested => g3_host::exit(0),
            WindowEvent::RedrawRequested => self.present(),
            WindowEvent::ModifiersChanged(m) => {
                let s = m.state();
                let bit = |on: bool, b: u8| if on { b } else { 0 };
                self.mods = (self.mods & 16)
                    | bit(s.contains(ModifiersState::SHIFT), 1)
                    | bit(s.contains(ModifiersState::CONTROL), 2)
                    | bit(s.contains(ModifiersState::ALT), 4)
                    | bit(s.contains(ModifiersState::SUPER), 8);
            }
            WindowEvent::CursorMoved { position, .. } => {
                let size = w.inner_size();
                let x = (position.x * W as f64 / size.width.max(1) as f64) as i32;
                let y = (position.y * H as f64 / size.height.max(1) as f64) as i32;
                self.pos = (x, y);
                self.sh.input(ev::IN_MOVE, self.mods, x, y, 0, 0);
            }
            WindowEvent::MouseInput { state, button, .. } => {
                let b = match button {
                    MouseButton::Left => 0,
                    MouseButton::Right => 1,
                    MouseButton::Middle => 2,
                    _ => return,
                };
                let kind = if state == ElementState::Pressed { ev::IN_DOWN } else { ev::IN_UP };
                self.sh.input(kind, self.mods, self.pos.0, self.pos.1, b, 0);
            }
            WindowEvent::MouseWheel { delta, .. } => {
                let dy = match delta {
                    MouseScrollDelta::LineDelta(_, y) => (y * 16.0) as i32,
                    MouseScrollDelta::PixelDelta(p) => p.y as i32,
                };
                self.sh.input(
                    ev::IN_WHEEL,
                    self.mods,
                    self.pos.0,
                    self.pos.1,
                    dy.clamp(-32768, 32767) as i16 as u16,
                    0,
                );
            }
            WindowEvent::KeyboardInput { event, .. } => {
                let PhysicalKey::Code(code) = event.physical_key else { return };
                let usage = keys::usage(code);
                if usage == 0x39 && event.state == ElementState::Pressed {
                    self.mods ^= 16;
                }
                let down = event.state == ElementState::Pressed;
                let ch =
                    if down { event.text.as_ref().and_then(|t| t.chars().next()).map_or(0, |c| c as u32) } else { 0 };
                let mods = self.mods | if event.repeat { 32 } else { 0 };
                self.sh.input(if down { ev::IN_KEY } else { ev::IN_KEYUP }, mods, self.pos.0, self.pos.1, usage, ch);
            }
            _ => {}
        }
    }

    fn about_to_wait(&mut self, el: &ActiveEventLoop) {
        let now = Instant::now();
        if now >= self.next {
            self.sh.retrace();
            self.next += Duration::from_micros(16_667);
            if self.next < now {
                self.next = now + Duration::from_micros(16_667);
            }
            let (gen, mouse, want_in) = {
                let st = self.sh.st.lock().unwrap();
                (st.vram.generation, st.mouse, st.sound_in)
            };
            if (gen, mouse) != self.shown {
                if let Some(w) = &self.window {
                    w.request_redraw();
                }
            }
            if want_in && self.audio.input.is_none() {
                self.audio.input = open_input(self.sh.clone());
            }
        }
        el.set_control_flow(ControlFlow::WaitUntil(self.next));
    }
}

struct Audio {
    _output: Option<cpal::Stream>,
    input: Option<cpal::Stream>,
}

/// The mixer's 44100 Hz frames on the host's output device at whatever rate it runs.
fn open_output(sh: Arc<Shared>) -> Option<cpal::Stream> {
    let dev = cpal::default_host().default_output_device()?;
    let cfg = dev.default_output_config().ok()?;
    let (rate, ch) = (cfg.sample_rate().0 as u64, cfg.channels() as usize);
    let mut phase = 0u64; // position in the 44100 Hz stream, 16.16
    let mut last = [0i16; 2];
    let mut cur = [0i16; 2];
    let mut next = move |sh: &Shared| -> [f32; 2] {
        phase += (44100u64 << 16) / rate;
        while phase >= 1 << 16 {
            phase -= 1 << 16;
            last = cur;
            sh.audio(&mut cur);
        }
        let f = phase as f32 / 65536.0;
        [0, 1].map(|i| (last[i] as f32 + (cur[i] as f32 - last[i] as f32) * f) / 32768.0)
    };
    let err = |_| {};
    let stream = match cfg.sample_format() {
        cpal::SampleFormat::F32 => dev.build_output_stream(
            &cfg.config(),
            move |out: &mut [f32], _: &cpal::OutputCallbackInfo| {
                for f in out.chunks_mut(ch) {
                    let s = next(&sh);
                    for (i, o) in f.iter_mut().enumerate() {
                        *o = s[i.min(1)];
                    }
                }
            },
            err,
            None,
        ),
        cpal::SampleFormat::I16 => dev.build_output_stream(
            &cfg.config(),
            move |out: &mut [i16], _: &cpal::OutputCallbackInfo| {
                for f in out.chunks_mut(ch) {
                    let s = next(&sh);
                    for (i, o) in f.iter_mut().enumerate() {
                        *o = (s[i.min(1)] * 32767.0) as i16;
                    }
                }
            },
            err,
            None,
        ),
        _ => return None,
    }
    .ok()?;
    stream.play().ok()?;
    Some(stream)
}

/// The host's microphone as 44100 Hz stereo frames, 1024 at a time.
fn open_input(sh: Arc<Shared>) -> Option<cpal::Stream> {
    let dev = cpal::default_host().default_input_device()?;
    let cfg = dev.default_input_config().ok()?;
    if cfg.sample_format() != cpal::SampleFormat::F32 {
        return None;
    }
    let (rate, ch) = (cfg.sample_rate().0 as u64, cfg.channels() as usize);
    let mut acc: Vec<i16> = Vec::with_capacity(2048);
    let mut phase = 0u64;
    let stream = dev
        .build_input_stream(
            &cfg.config(),
            move |data: &[f32], _: &cpal::InputCallbackInfo| {
                for f in data.chunks(ch) {
                    // nearest-frame conversion to 44100 Hz
                    phase += 44100;
                    while phase >= rate {
                        phase -= rate;
                        let l = (f[0].clamp(-1.0, 1.0) * 32767.0) as i16;
                        let r = (f[ch.min(2) - 1].clamp(-1.0, 1.0) * 32767.0) as i16;
                        acc.extend_from_slice(&[l, r]);
                        if acc.len() == 2048 {
                            sh.audio_in(&acc);
                            acc.clear();
                        }
                    }
                }
            },
            |_| {},
            None,
        )
        .ok()?;
    stream.play().ok()?;
    Some(stream)
}

/// Opens the window and the audio output and serves them until the process ends. Must be
/// called on the process's first thread.
pub fn run(sh: Arc<Shared>, title: &str) -> ! {
    let el = EventLoop::new().expect("the host has no display");
    let audio = Audio { _output: open_output(sh.clone()), input: None };
    let mut app = App {
        sh,
        title: title.into(),
        window: None,
        surface: None,
        mods: 0,
        pos: (0, 0),
        next: Instant::now(),
        shown: (u64::MAX, (0, 0)),
        frame: vec![0; W * H],
        audio,
    };
    let _ = el.run_app(&mut app);
    g3_host::exit(0)
}

/// The console of a machine process: the window, unless `G3_VIDEO=none`.
pub fn console() -> ! {
    if std::env::var("G3_VIDEO").as_deref() == Ok("none") {
        g3_host::machine::run_headless()
    }
    run(g3_host::machine::shared(), "Fantasy G3")
}
