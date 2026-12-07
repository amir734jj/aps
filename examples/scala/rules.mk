RUN_CLASSES = $(addsuffix .class,${RUNS})
RUN_TARGETS = $(addsuffix .run,${RUNS})
TEST_TARGETS = $(addsuffix .test,${RUNS})
BUILD_NAMES = $(sort ${RUNS} $(basename $(filter %.aps,${AST} ${SHARED_SOURCES} $(wildcard *.aps))))

MODULE_CONFIG ?= Makefile ast.mk scala/scala.mk
BUILD_CONFIG = ../scala/Makefile ../scala/rules.mk ../scala/example.mk ../common.mk ${MODULE_CONFIG}

.PHONY: ${RUN_CLASSES} ${RUN_TARGETS} ${TEST_TARGETS}

${RUN_CLASSES}: %.class: %

${RUN_TARGETS}: %.run: %

${TEST_TARGETS}: %.test: %

BUILD_DIR = ${OUT}/${BUILD_NAME}
BUILD_SOURCES = $(sort ${AST} ${SHARED_SOURCES} ${INPUT_APS} ${INPUT_SCALA})
BUILD_APS = $(filter %.aps,${BUILD_SOURCES})
BUILD_HANDCODE = $(filter %.scala,${BUILD_SOURCES})
BUILD_SCALA = $(addprefix ${BUILD_DIR}/,$(BUILD_APS:.aps=.scala))

PARSER_FILES = $(addprefix ${PARSER_BASENAME},Scanner.scala Parser.scala Tokens.scala)
PARSER_SCALA = $(if ${PARSER_BASENAME},$(addprefix ${BUILD_DIR}/,${PARSER_FILES}))
PARSER_BASE = $(addsuffix ParserBase.scala,${PARSER_BASENAME})

.PHONY: build execute generate

$(if $(filter build execute generate,${MAKECMDGOALS}),$(if $(strip ${BUILD_NAME}),,$(error BUILD_NAME must specify a run)))

build: ${BUILD_DIR}/.compiled
	@test -f "${BUILD_DIR}/${MAIN_CLASS}.class" || \
	  { echo "Missing main class ${MAIN_CLASS} in ${BUILD_DIR}" >&2; exit 1; }

execute: build
	${SCALA_RUNNER} ${JVMFLAGS} -cp ${BUILD_DIR}:$(abspath ${APSLIB}) ${MAIN_CLASS} ${ARGS}

generate: ${BUILD_SCALA}

${BUILD_DIR}/.compiled: ${BUILD_SCALA} ${BUILD_HANDCODE} \
	${PARSER_SCALA} ${PARSER_BASE} ${APSLIB} ${BUILD_CONFIG}
	mkdir -p $(@D)
	find "$(@D)" -maxdepth 1 -type f -name '*.class' -delete
	${SCALAC} -cp $(abspath ${APSLIB}) -d $(@D) $(filter %.scala,$^)
	@touch $@

${BUILD_DIR}/%.scala: %.aps ${BUILD_APS} ${APS2SCALA} ${BUILD_CONFIG}
	mkdir -p $(@D)
	cd $(@D) && $(abspath ${APS2SCALA}) ${APS2SCALAFLAGS} \
	  $(if $(filter $*,${TREE_MODULES}),,${EVALUATOR_FLAGS}) $*

${BUILD_DIR}/%.lex: ${LEXER} %.lex.scala ${BUILD_CONFIG}
	mkdir -p $(@D)
	cat $(filter %.lex.scala,$^) $(filter %.lex,$^) > $@

${BUILD_DIR}/%.y: ${PARSER} %.y.scala ${BUILD_CONFIG}
	mkdir -p $(@D)
	cat $(filter %.y,$^) $(filter %.y.scala,$^) > $@

${BUILD_DIR}/%Scanner.scala: ${BUILD_DIR}/%.lex ${SCALAFLEX}
	cd $(@D) && java -jar $(abspath ${SCALAFLEX}) --scala $(notdir $<)

${BUILD_DIR}/%Parser.scala ${BUILD_DIR}/%Tokens.scala &: ${BUILD_DIR}/%.y ${SCALABISON}
	cd $(@D) && bison -v $(notdir $<)
	rm $(basename $<).tab.c
	cd $(@D) && ${SCALA_RUNNER} -classpath $(abspath ${SCALABISON}) \
	  edu.uwm.cs.scalabison.RunGenerator $(notdir $<)
