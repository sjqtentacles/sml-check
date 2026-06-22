# sml-check build
#
#   make            build the test binary with MLton (default)
#   make test       build + run tests under MLton
#   make test-poly  build + run tests under Poly/ML (via tools/polybuild)
#   make all-tests  run the suite under both compilers
#   make example    build + run the worked example (writes examples/output.txt)
#   make clean      remove build artifacts

MLTON      ?= mlton
POLY       ?= poly
BIN        := bin
LIBDIR     := src
VENDOR     := lib/github.com/sjqtentacles
TEST_MLB   := test/sources.mlb
EX_MLB     := examples/sources.mlb
SRCS       := $(wildcard $(LIBDIR)/*.sml $(LIBDIR)/*.sig $(LIBDIR)/*.mlb) \
              $(wildcard $(VENDOR)/sml-prng/*.sml $(VENDOR)/sml-prng/*.sig) \
              $(wildcard $(VENDOR)/sml-test/*.sml $(VENDOR)/sml-test/*.sig) \
              $(wildcard test/*.sml) $(TEST_MLB)

.PHONY: all test poly test-poly all-tests example example-poly clean

all: $(BIN)/test-mlton

$(BIN)/test-mlton: $(SRCS) | $(BIN)
	$(MLTON) -output $@ $(TEST_MLB)

test: $(BIN)/test-mlton
	$(BIN)/test-mlton

poly: $(BIN)/test-poly

$(BIN)/test-poly: $(SRCS) tools/polybuild | $(BIN)
	sh tools/polybuild -o $@ $(TEST_MLB)

test-poly: $(BIN)/test-poly
	$(BIN)/test-poly

all-tests: test test-poly

example: $(BIN)/example | $(BIN)
	$(BIN)/example | tee examples/output.txt

$(BIN)/example: $(SRCS) examples/example.sml examples/main.sml $(EX_MLB) | $(BIN)
	$(MLTON) -output $@ $(EX_MLB)

example-poly: tools/polybuild | $(BIN)
	sh tools/polybuild -o $(BIN)/example-poly $(EX_MLB)
	$(BIN)/example-poly

$(BIN):
	mkdir -p $(BIN)

clean:
	rm -rf $(BIN)
