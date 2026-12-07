# IODELAY grouping for the scoria DDR3 build: Vivado's DRC needs every
# IDELAYE2 / ODELAYE2 in the IDELAYCTRL's IODELAY_GROUP, and the migen
# conversion of the standalone k7ddrphy drops the attribute (zero occurrences
# in the emitted k7ddrphy.v). One IDELAYCTRL, one PHY, one group.
set_property IODELAY_GROUP scoria_iodelay [get_cells -hier -filter {REF_NAME == IDELAYCTRL}]
set_property IODELAY_GROUP scoria_iodelay [get_cells -hier -filter {REF_NAME == IDELAYE2}]
set_property IODELAY_GROUP scoria_iodelay [get_cells -hier -filter {REF_NAME == ODELAYE2}]
