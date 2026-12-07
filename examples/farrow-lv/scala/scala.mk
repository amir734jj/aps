PARSER_BASENAME = FarrowLv

RUNS = farrow-lv

farrow-lv: APS = farrow-lv.aps
farrow-lv: SCALA = farrow-lv-driver.scala
farrow-lv: MAIN = FarrowLvDriver
farrow-lv: EVALUATORS = DYNAMIC STATIC
