PARSER_BASENAME = FarrowUbd

RUNS = farrow-ubd farrow-ubd-fiber

farrow-ubd: APS = farrow-ubd.aps
farrow-ubd: SCALA = farrow-ubd-driver.scala
farrow-ubd: MAIN = FarrowUbdDriver
farrow-ubd: EVALUATORS = DYNAMIC STATIC FARROW

farrow-ubd-fiber: APS = farrow-ubd-fiber.aps
farrow-ubd-fiber: SCALA = farrow-ubd-fiber-driver.scala
farrow-ubd-fiber: MAIN = FarrowUbdFiberDriver
farrow-ubd-fiber: EVALUATORS = DYNAMIC STATIC
