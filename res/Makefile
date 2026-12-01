# Res: derive the running interpreter from the HOL source.  No HOL is run here.
#   make derive   res/hol/*.sml  ->  gen/res.cml        (res/derive, Rust)
#   make          gen/res.cml + run/*.cml  ->  build/ressim   (release CakeML compiler, native)
#   make check    the committed gen/res.cml is what the HOL source derives to
CARGO_TARGET_DIR ?= $(abspath ../machine/target)
export CARGO_TARGET_DIR
DERIVE = $(CARGO_TARGET_DIR)/release/res-derive
HOLSRC = hol/resBaseScript.sml hol/resSyntaxScript.sml hol/resTextScript.sml \
         hol/resCodecScript.sml hol/resCheckScript.sml hol/resMachineScript.sml \
         hol/resKernelScript.sml hol/resSimScript.sml
CAKE_TAG = v3400
ARCH := $(shell uname -m | sed 's/arm64/arm8/;s/aarch64/arm8/;s/x86_64/x64/')
CAKE = build/$(ARCH)/cake

all: build/ressim

$(DERIVE): derive/src/main.rs derive/Cargo.toml
	cargo build --release --manifest-path derive/Cargo.toml

derive gen/res.cml: $(DERIVE) $(HOLSRC) derive/prelude.cml
	$(DERIVE) gen/res.cml derive/prelude.cml $(HOLSRC)

check: $(DERIVE)
	$(DERIVE) build/res.check.cml derive/prelude.cml $(HOLSRC)
	cmp build/res.check.cml gen/res.cml && echo "gen/res.cml is the derivation of res/hol"

# the CakeML release compiler (bootstrapped; its binary is under upstream's theorem, not ours)
build/$(ARCH)/cake.S:
	mkdir -p build/$(ARCH)
	curl -sL https://github.com/CakeML/cakeml/releases/download/$(CAKE_TAG)/cake-$(ARCH)-64.tar.gz | tar xz -C build/$(ARCH) --strip-components 1

$(CAKE): build/$(ARCH)/cake.S
	cc -O2 -c build/$(ARCH)/basis_ffi.c -o build/$(ARCH)/basis_ffi.o
	cc build/$(ARCH)/cake.S build/$(ARCH)/basis_ffi.o -o $(CAKE) -lm 2>/dev/null

build/ressim: gen/res.cml run/sim.cml $(CAKE)
	cat gen/res.cml run/sim.cml > build/ressim.cml
	CML_HEAP_SIZE=2000 CML_STACK_SIZE=1000 $(CAKE) --target=$(ARCH) < build/ressim.cml > build/ressim.S
	cc build/ressim.S build/$(ARCH)/basis_ffi.o -o build/ressim -lm 2>/dev/null

.PHONY: all derive check
