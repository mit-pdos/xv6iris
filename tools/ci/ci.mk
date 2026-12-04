# The whole CI sequence as make targets (included by the top-level Makefile).
# tools/ci/run_all.sh is the entry point .github/workflows/lean-ci.yml calls, one
# step at a time; its header lists the steps.

.PHONY: ci ci-steps cone-weak

## ci: [lean] every CI step in order, as .github/workflows/lean-ci.yml runs them (tools/ci/run_all.sh)
ci:
	tools/ci/run_all.sh

## ci-steps: the names of the CI steps; run one with `tools/ci/run_all.sh STEP`
ci-steps:
	@tools/ci/run_all.sh --list

## cone-weak: [lean] the weak tier's completeness theorem is Sail-free and bv_decide-free (tools/ci/cone_weak.sh; also a `ci` step)
cone-weak:
	tools/ci/cone_weak.sh --build
