SRCDIR = src
BUILDDIR = bin

INPUTS = $(wildcard $(SRCDIR)/*.v)
OUTPUTS = $(patsubst $(SRCDIR)/%.v, $(BUILDDIR)/%.v, $(INPUTS))

all: $(BUILDDIR)/Makefile $(OUTPUTS)
	@$(MAKE) -s -C $(BUILDDIR)
clean:
	@rm -rf $(BUILDDIR)/*
.PHONY: all clean

$(BUILDDIR)/%.v: $(SRCDIR)/%.v
	@mkdir -p $(@D)
	@cp $< $@
	@echo "==> $@"
$(BUILDDIR)/Makefile: $(BUILDDIR)/_RocqProject
	@mkdir -p $(@D)
	@cd $(BUILDDIR) && rocq makefile -f _RocqProject -o Makefile
	@echo "==> $@"
$(BUILDDIR)/_RocqProject: $(SRCDIR)/_RocqProject
	@mkdir -p $(@D)
	@cp $< $(BUILDDIR)/
	@echo "==> $@"