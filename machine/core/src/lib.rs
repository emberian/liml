//! The fantasy G3's hardware, the part that is pure: every device as code over an abstract
//! file system and abstract byte streams, and beside each its reference model (`oracle`),
//! the state machine design/MACHINE.md states as the device's contract.
pub mod codec;
pub mod cut;
pub mod events;
pub mod fs;
pub mod legacy;
pub mod log;
pub mod logdev;
pub mod oracle;
pub mod sound;
pub mod store;
pub mod video;
pub mod wide;
