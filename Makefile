PYTHON ?= python3
HOLMAKE ?= $(if $(HOLDIR),$(HOLDIR)/bin/Holmake,Holmake)
HOL ?= $(if $(HOLDIR),$(HOLDIR)/bin/hol,hol)

VAT_THEORIES = carryAlgebra liveVat vatComposition portView vatTurns vatProgram traceView \
               residentExpr residentSource residentRefine historyExtension foliationClock \
               fiberEvidence regraftGuard foliationSettlement observerRepair observerCalibration \
               commonWitness clockClass witnessBinding witnessHole witnessInventory transportSource \
               witnessTransport transportPolicy escrowLedger

.PHONY: demo resident observe refoliate witness transport spatial escrow test kernel proof translation differential check-assembly

demo: kernel
	$(PYTHON) -B examples/living_image.py

resident: kernel
	$(PYTHON) -B examples/resident_query.py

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

test: kernel
	$(PYTHON) -B -m unittest discover -s tests -v
	$(PYTHON) -B cluster/test_cluster.py -v

proof:
	cd hol && "$(HOLMAKE)" --nolmbc -j1 $(addsuffix Theory.uo,$(VAT_THEORIES))

translation: proof
	@test -n "$(CAKEMLDIR)" || { echo "Set CAKEMLDIR to a built CakeML source tree." >&2; exit 1; }
	cd cake && "$(HOLMAKE)" --nolmbc --no_prereqs -j1 foliationExecutionTheory.uo foliationAdmissionTheory.uo witnessAdmissionTheory.uo transportExecutionTheory.uo authoredRouteTheory.uo vatTranslationTheory.uo
	"$(HOL)" run -q -b "$(CAKEMLDIR)/misc/cakeml-heap" cake/exportKernel.sml

differential: translation kernel
	$(PYTHON) -B tests/check_kernel.py

check-assembly:
	$(PYTHON) cake/replay.py --check
