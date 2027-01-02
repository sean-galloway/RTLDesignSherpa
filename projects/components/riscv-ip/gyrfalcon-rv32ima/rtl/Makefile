# riscv-ip/gyrfalcon-rv32ima lint. All logic lives in rtl/make/area.mk - keep this file at four lines.
AREA     := gyrfalcon
RDS_ROOT := $(if $(REPO_ROOT),$(REPO_ROOT),$(shell git rev-parse --show-toplevel))
EXTRA_INCLUDES := $(RDS_ROOT)/projects/components/riscv-ip/lint/riscv_ip.vlt
include $(RDS_ROOT)/rtl/make/area.mk
