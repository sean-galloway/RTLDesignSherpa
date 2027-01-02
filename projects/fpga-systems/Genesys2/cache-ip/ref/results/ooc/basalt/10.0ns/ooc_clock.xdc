create_clock -name aclk -period 10.0 [get_ports aclk]
set_clock_uncertainty -setup 0.2 [get_clocks aclk]
