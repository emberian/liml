PYTHON ?= python3
HOLMAKE ?= $(if $(HOLDIR),$(HOLDIR)/bin/Holmake,Holmake)
HOL ?= $(if $(HOLDIR),$(HOLDIR)/bin/hol,hol)

.PHONY: demo test kernel proof translation differential check-assembly

demo: kernel
	$(PYTHON) -B examples/living_image.py

kernel:
	@cake/vat-worker --build

test: kernel
	$(PYTHON) -B tests/test_vat.py -v
	$(PYTHON) -B cluster/test_cluster.py -v

proof:
	cd hol && "$(HOLMAKE)" --nolmbc -j1 carryAlgebraTheory.uo liveVatTheory.uo vatCompositionTheory.uo portViewTheory.uo vatTurnsTheory.uo vatProgramTheory.uo

translation: proof
	@test -n "$(CAKEMLDIR)" || { echo "Set CAKEMLDIR to a built CakeML source tree." >&2; exit 1; }
	cd cake && "$(HOLMAKE)" --nolmbc --no_prereqs -j1 vatTranslationTheory.uo
	"$(HOL)" run -q -b "$(CAKEMLDIR)/misc/cakeml-heap" cake/exportKernel.sml

differential: translation kernel
	$(PYTHON) -B tests/check_kernel.py

check-assembly:
	$(PYTHON) cake/replay.py --check
