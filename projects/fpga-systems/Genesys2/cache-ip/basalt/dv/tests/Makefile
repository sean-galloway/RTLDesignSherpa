# basalt TASK-002 on the Genesys2: basalt in front of gabbro, the board sequences in sim.
# Usage: make clean-all && make run-all-{gate,func,full}-parallel
AREA        := genesys2-basalt
RDS_ROOT    := $(if $(REPO_ROOT),$(REPO_ROOT),$(shell git rev-parse --show-toplevel))
include $(RDS_ROOT)/make/tests.mk
