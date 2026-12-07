PARSER_BASENAME = NestedUbd

RUNS = baseline fiber

baseline: APS = nested-ubd.aps
baseline: SCALA = nested-ubd-driver.scala
baseline: MAIN = NestedUbdDriver
baseline: EVALUATORS = DYNAMIC STATIC FARROW

fiber: APS = nested-ubd-fiber.aps
fiber: SCALA = nested-ubd-fiber-driver.scala
fiber: MAIN = NestedUbdFiberDriver
fiber: EVALUATORS = DYNAMIC STATIC