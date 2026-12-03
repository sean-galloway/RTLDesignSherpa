# IODELAY grouping for the gabbro DDR3 build (scoria's file, its reason
# unchanged): Vivado's DRC needs every IDELAYE2 / ODELAYE2 in the IDELAYCTRL's
# IODELAY_GROUP, and the migen conversion of the standalone k7ddrphy drops the
# attribute. One IDELAYCTRL, one PHY, one group.
set_property IODELAY_GROUP gabbro_iodelay [get_cells -hier -filter {REF_NAME == IDELAYCTRL}]
set_property IODELAY_GROUP gabbro_iodelay [get_cells -hier -filter {REF_NAME == IDELAYE2}]
set_property IODELAY_GROUP gabbro_iodelay [get_cells -hier -filter {REF_NAME == ODELAYE2}]
