.PHONY: check agda postulate-check clean

AGDA ?= agda
ROOT := ../..

check: agda postulate-check

# Run from GTSFImp/, whose modules have no library file.  The two SIL
# versions each ship an `EquivalenceRelation`, so each check sees one.
agda:
	cd $(ROOT) && $(AGDA) --safe -v0 -i . -i experiments/sil/sil1 \
		experiments/sil/SIL1Proofs.agda
	cd $(ROOT) && $(AGDA) --safe -v0 -i . -i experiments/sil/sil2 \
		experiments/sil/SIL2Slice.agda
	cd $(ROOT) && $(AGDA) --safe -v0 -i . -i experiments/sil/sil2 \
		experiments/sil/SIL2Param.agda

postulate-check:
	@! grep -rnE 'postulate|\{!|TERMINATING|NON_TERMINATING|NON_COVERING|NO_POSITIVITY_CHECK|NO_UNIVERSE_CHECK' \
		--include='*.agda' . \
		| grep -v '^[^:]*:[0-9]*: *--' \
		| grep . \
	|| { echo "postulate-check: FAILED (see matches above)"; exit 1; }
	@echo "postulate-check: OK (no postulates or unsafe pragmas)"

clean:
	rm -f *.agdai sil1/*.agdai sil2/*.agdai
