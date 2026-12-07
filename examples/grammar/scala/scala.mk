PARSER_BASENAME = Grammar

RUNS = first follow nullable

first: APS = first.aps
first: SCALA = first-driver.scala
first: MAIN = FirstDriver
first: EVALUATORS = DYNAMIC STATIC

follow: APS = follow.aps
follow: SCALA = follow-driver.scala
follow: MAIN = FollowDriver
follow: EVALUATORS = DYNAMIC STATIC

nullable: APS = nullable.aps
nullable: SCALA = nullable-driver.scala
nullable: MAIN = NullableDriver
nullable: EVALUATORS = DYNAMIC STATIC
