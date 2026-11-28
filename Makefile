PYTHON ?= python3
HOLMAKE ?= $(if $(HOLDIR),$(HOLDIR)/bin/Holmake,Holmake)
HOL ?= $(if $(HOLDIR),$(HOLDIR)/bin/hol,hol)
HOL_HEAP_MB ?= 5120

# Every checked theory in a layer participates in its public build.
theory_targets = $(patsubst %Script.sml,%Theory.uo,$(notdir $(wildcard $(1)/*Script.sml)))

.PHONY: function-worker function-translation halfway historical demo resident grow handoff observe refoliate witness transport spatial escrow test test-hol-programs kernel proof translation differential check-assembly cubical metatheory

demo: kernel
	$(PYTHON) -B examples/living_image.py

resident: kernel
	$(PYTHON) -B examples/resident_query.py

grow: kernel
	$(PYTHON) -B examples/growing_request.py

halfway: kernel
	$(PYTHON) -B examples/halfway_conversion.py

historical: kernel
	$(PYTHON) -B examples/historical_conversion.py

handoff: kernel
	$(PYTHON) -B examples/capsule_handoff.py

observe: kernel
	$(PYTHON) -B examples/revise_instrument.py

refoliate: kernel
	$(PYTHON) -B examples/refoliate.py

witness: kernel
	$(PYTHON) -B examples/witness_hole.py

transport: kernel
	$(PYTHON) -B examples/transport_witness.py

spatial: kernel
	$(PYTHON) -B examples/spatial_live.py

escrow: kernel
	$(PYTHON) -B examples/maintenance_escrow.py

kernel:
	@cake/vat-worker --build

function-worker:
	@cake/function-worker --build

function-translation:
	@test -n "$(CAKEMLDIR)" || { echo "Set CAKEMLDIR to a built CakeML source tree." >&2; exit 1; }
	cd cake && "$(HOLMAKE)" --nolmbc --heap-size=$(HOL_HEAP_MB) -j1 conversionFunctionTranslationTheory.uo
	"$(HOL)" --maxheap $(HOL_HEAP_MB) run -q -b "$(CAKEMLDIR)/misc/cakeml-heap" cake/exportFunction.sml

# The dynamic evaluator loads both theories even on a run without a handoff.
# Build them together when the optional HOL toolchain is available.
test-hol-programs:
	@if command -v "$(HOLMAKE)" >/dev/null && command -v "$(HOL)" >/dev/null; then \
		cd hol && "$(HOLMAKE)" --nolmbc -j1 dynamicVatModelTheory.uo dynamicHandoffTheory.uo; \
	fi

test: kernel test-hol-programs
	$(PYTHON) -B -m unittest discover -s tests -v
	$(PYTHON) -B -m unittest cake.interactionNetChecks cake.interactionResidentChecks
	$(PYTHON) -B cluster/test_cluster.py -v

proof:
	cd hol && "$(HOLMAKE)" --nolmbc -j1 $(call theory_targets,hol)

translation: proof
	@test -n "$(CAKEMLDIR)" || { echo "Set CAKEMLDIR to a built CakeML source tree." >&2; exit 1; }
	cd cake && "$(HOLMAKE)" --nolmbc --no_prereqs --heap-size=$(HOL_HEAP_MB) -j1 $(call theory_targets,cake)
	"$(HOL)" --maxheap $(HOL_HEAP_MB) run -q -b "$(CAKEMLDIR)/misc/cakeml-heap" cake/exportKernel.sml

differential: translation kernel
	$(PYTHON) -B tests/check_kernel.py

cubical:
	cubical/check.sh

metatheory: translation cubical

check-assembly:
	$(PYTHON) cake/replay.py --check
