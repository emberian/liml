# netstore: derive the running programs from the HOL source (res/derive), as res and desk do.
#   make            gen/ns.cml, build/nstest (the decisions, tested with no machine), build/netstore
#   make check      the committed gen/ns.cml is what the HOL source derives to; the unit tests
#   make two        two machines on this host through a hostile wire (tests/two.sh)
CARGO_TARGET_DIR ?= $(abspath ../machine/target)
export CARGO_TARGET_DIR
DERIVE = $(CARGO_TARGET_DIR)/release/res-derive
RES = ../res
HOLSRC = $(RES)/hol/resBaseScript.sml hol/nsHashScript.sml hol/nsLogScript.sml hol/nsSyncScript.sml \
         hol/nsGateScript.sml
ARCH := $(shell uname -m | sed 's/arm64/arm8/;s/aarch64/arm8/;s/x86_64/x64/')
CAKE = $(RES)/build/$(ARCH)/cake
BASIS = $(RES)/build/$(ARCH)/basis_ffi.o

all: build/nstest build/netstore

$(DERIVE) $(CAKE):
	$(MAKE) -C $(RES) build/ressim

derive gen/ns.cml: $(DERIVE) $(HOLSRC) $(RES)/derive/prelude.cml
	$(DERIVE) gen/ns.cml $(RES)/derive/prelude.cml $(HOLSRC)

# the decisions with no machine under them: hash vectors, chains, segments, cuts, and two
# replicators joined by a wire that loses, repeats, reorders and damages (in ML)
build/nstest: gen/ns.cml run/test.cml $(CAKE)
	mkdir -p build
	cat gen/ns.cml run/test.cml > build/nstest.cml
	CML_HEAP_SIZE=1000 CML_STACK_SIZE=500 $(CAKE) --target=$(ARCH) < build/nstest.cml > build/nstest.S
	cc build/nstest.S $(BASIS) -o build/nstest -lm 2>/dev/null

# the replicator as a process of the fantasy G3
build/netstore: gen/ns.cml run/host.cml $(CAKE)
	mkdir -p build
	cat gen/ns.cml run/host.cml > build/netstore.cml
	CML_HEAP_SIZE=1000 CML_STACK_SIZE=500 $(CAKE) --target=$(ARCH) < build/netstore.cml > build/netstore.S
	../machine/link.sh machine build/netstore.S build/netstore

check: build/nstest $(DERIVE)
	$(DERIVE) build/ns.check.cml $(RES)/derive/prelude.cml $(HOLSRC)
	cmp build/ns.check.cml gen/ns.cml && echo "gen/ns.cml is the derivation of netstore/hol"
	build/nstest

two: build/netstore build/pp
	sh tests/two.sh

# a vat that passes a message back and forth, for tests/two.sh
build/pp: gen/ns.cml run/pp.cml $(CAKE)
	cat gen/ns.cml run/pp.cml > build/pp.cml
	CML_HEAP_SIZE=1000 CML_STACK_SIZE=500 $(CAKE) --target=$(ARCH) < build/pp.cml > build/pp.S
	../machine/link.sh machine build/pp.S build/pp

.PHONY: all derive check two
