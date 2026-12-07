include scala/scala.mk

.DEFAULT_GOAL := test

export AST LEXER PARSER
export $(filter TEST_RUNS TEST_PROGRAMS,$(.VARIABLES))

.PHONY: ${RUNS}

${RUNS}:
	+$(MAKE) -f ../scala/Makefile $@

%.scala: %.aps
	+$(MAKE) -f ../scala/Makefile $@

%.class %.run %.test:
	+$(MAKE) -f ../scala/Makefile $@

test:
	+$(MAKE) -f ../scala/Makefile test

scala:
	+$(MAKE) -f ../scala/Makefile all
