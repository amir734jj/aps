.DEFAULT_GOAL := all
APSTOP = ../..
AST ?= $(error Invoke the Scala build through the example Makefile)
SCALAC = scalac -J-Xmx4g
SCALA_RUNNER = scala
JVMFLAGS = -J-Xss64m -J-Xmx16g
APSLIB = ${APSTOP}/lib/aps-library.jar
SCALABISON = ${HOME}/git/scala-bison/scala-bison-2.13.jar
SCALAFLEX = ${HOME}/Documents/Courses/sp26-cs654/etc/JFlex.jar
APS2SCALA = ${APSTOP}/bin/aps2scala
AST_DIRS := $(sort $(patsubst %/,%,$(dir $(wildcard ../*/*.aps))))
APSPATH = $(subst $() $(),:,$(abspath ${AST_DIRS} ${APSTOP}/base))
APS2SCALAFLAGS = -p ${APSPATH} -G
EVALUATOR ?= DYNAMIC

OUTPUT_DYNAMIC = dynamic
OUTPUT_STATIC = static
OUTPUT_FARROW = farrow
OUTPUT_SCC = scc
ifeq (${OUTPUT_${EVALUATOR}},)
$(error Unknown EVALUATOR '${EVALUATOR}'; expected DYNAMIC, STATIC, FARROW or SCC)
endif

OUT = ../scala/${OUTPUT_${EVALUATOR}}
FLAGS_STATIC = -S -C
FLAGS_FARROW = -F
FLAGS_SCC = -C
EVALUATOR_FLAGS = ${FLAGS_${EVALUATOR}}
TREE_MODULES := $(basename ${AST})

vpath %.aps ${AST_DIRS}
vpath %.scala scala

include scala/scala.mk

define validate-run
$(if $(strip ${APS}),,$(error $@: APS must specify an .aps input))
$(if $(filter-out %.aps,${APS}),$(error $@: APS must contain only .aps inputs))
$(if $(strip ${SCALA}),,$(error $@: SCALA must specify a .scala input))
$(if $(filter-out %.scala,${SCALA}),$(error $@: SCALA must contain only .scala inputs))
$(if $(filter 1,$(words ${MAIN})),,$(error $@: MAIN must specify one main object))
$(if $(strip ${EVALUATORS}),,$(error $@: EVALUATORS must specify evaluators))
$(if $(filter-out DYNAMIC STATIC FARROW SCC,${EVALUATORS}),$(error $@: unknown EVALUATORS: ${EVALUATORS}))
endef

TEST_RUNS ?= ${RUNS}
ifneq ($(filter-out ${RUNS},${TEST_RUNS}),)
$(error Unknown TEST_RUNS: $(filter-out ${RUNS},${TEST_RUNS}))
endif
TEST_PROGRAMS ?= programs/*
TEST_INPUTS = $(foreach pattern,$(TEST_PROGRAMS),$(or $(wildcard $(pattern)),$(error No program files found for: $(pattern))))
include ../scala/rules.mk

.PHONY: all clean run test ${RUNS}
.DELETE_ON_ERROR:
.SECONDARY:

all: ${RUNS}

# Alias targets depend on the bare run so its target-specific settings are active.
${RUNS}:
	$(validate-run)
	+$(MAKE) -f ../scala/Makefile BUILD_NAME='$@' \
	  INPUT_APS='${APS}' INPUT_SCALA='${SCALA}' MAIN_CLASS='${MAIN}' \
	  INPUT_EVALUATORS='${EVALUATORS}' \
	  $(or $(strip \
	    $(if $(filter run $@.run,${MAKECMDGOALS}),execute) \
	    $(if $(filter $@.test,${MAKECMDGOALS})$(and $(filter test,${MAKECMDGOALS}),$(filter $@,${TEST_RUNS})),compare)),build)

.PHONY: compare
compare:
	@status=0; \
	for program in $(foreach input,$(TEST_INPUTS),'$(input)'); do \
	  bash ../scala/compare-evaluators.sh '${BUILD_NAME}' "$$program" \
	    '${INPUT_EVALUATORS}' || status=1; \
	done; \
	exit $$status

test: $(addsuffix .test,${TEST_RUNS})

run: ${RUN_TARGETS}

%.scala: %.aps
	+$(MAKE) -f ../scala/Makefile BUILD_NAME='$*' INPUT_APS='$*.aps' generate

clean:
	rm -rf $(foreach output,dynamic static farrow scc,$(addprefix ../scala/$(output)/,${BUILD_NAMES}))
