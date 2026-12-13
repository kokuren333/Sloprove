# From repository root, use make -f kernel/rv64/Makefile rv64
.PHONY: rv64 rv64-limited
rv64 rv64-limited:
	lake build AxiomVM.RV64
	bash kernel/rv64/build.sh $@ "$(RUNTIME)"
