# riscv-ip only: each rung's rtl/ and dv/tests/ Makefiles, nothing outside this
# directory.  Source env_python at the repo root first.

AREAS := common-rv32i kestrel-rv32i merlin-rv32i peregrine-rv32im \
         gyrfalcon-rv32ima gatling-rv32i

TEST_TARGETS := run-all-gate-parallel run-all-func-parallel run-all-full-parallel clean-all

.DEFAULT_GOAL := help
.PHONY: help lint $(TEST_TARGETS)

help:
	@echo "make lint                    Lint every riscv-ip area"
	@echo "make run-all-gate-parallel   (also -func-, -full-) Run every area's tests"
	@echo "make clean-all               Clean every area's test builds"

lint:
	@for a in $(AREAS); do $(MAKE) -C $$a/rtl lint-all || exit 1; done

$(TEST_TARGETS):
	@for a in $(AREAS); do $(MAKE) -C $$a/dv/tests $@ || exit 1; done
