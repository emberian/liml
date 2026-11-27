PYTHON ?= python3
HOLMAKE ?= $(if $(HOLDIR),$(HOLDIR)/bin/Holmake,Holmake)
HOL ?= $(if $(HOLDIR),$(HOLDIR)/bin/hol,hol)

.PHONY: demo resident observe test kernel proof translation differential check-assembly

demo: kernel
	$(PYTHON) -B examples/living_image.py

resident: kernel
	$(PYTHON) -B examples/resident_query.py

observe: kernel
	$(PYTHON) -B examples/revise_instrument.py

kernel:
	@cake/vat-worker --build

test: kernel
	$(PYTHON) -B -m unittest discover -s tests -v
	$(PYTHON) -B cluster/test_cluster.py -v

proof:
	cd hol && "$(HOLMAKE)" --nolmbc -j1 carryAlgebraTheory.uo liveVatTheory.uo vatCompositionTheory.uo portViewTheory.uo vatTurnsTheory.uo vatProgramTheory.uo traceViewTheory.uo residentExprTheory.uo residentSourceTheory.uo residentRefineTheory.uo

translation: proof
	@test -n "$(CAKEMLDIR)" || { echo "Set CAKEMLDIR to a built CakeML source tree." >&2; exit 1; }
	cd cake && "$(HOLMAKE)" --nolmbc --no_prereqs -j1 vatTranslationTheory.uo
	"$(HOL)" run -q -b "$(CAKEMLDIR)/misc/cakeml-heap" cake/exportKernel.sml

differential: translation kernel
	$(PYTHON) -B tests/check_kernel.py

check-assembly:
	$(PYTHON) cake/replay.py --check
