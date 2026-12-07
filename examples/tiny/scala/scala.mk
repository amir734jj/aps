SHARED_SOURCES = tiny-parser.handcode.scala

RUNS = broad-fiber-cycle below-fiber-cycle below-single-fiber-cycle \
	local-fiber-cycle test-coll test-use-coll test-cycle use-global \
	test-fields test-for test-for-patterns test-case-patterns \
	test-nested-patterns test-finish

broad-fiber-cycle: APS = broad-fiber-cycle.aps
broad-fiber-cycle: SCALA = broad-fiber-cycle-driver.scala
broad-fiber-cycle: MAIN = BroadFiberCycleDriver
broad-fiber-cycle: EVALUATORS = DYNAMIC STATIC

below-fiber-cycle: APS = below-fiber-cycle.aps
below-fiber-cycle: SCALA = below-fiber-cycle-driver.scala
below-fiber-cycle: MAIN = BelowFiberCycleDriver
below-fiber-cycle: EVALUATORS = DYNAMIC STATIC

below-single-fiber-cycle: APS = below-single-fiber-cycle.aps
below-single-fiber-cycle: SCALA = below-single-fiber-cycle-driver.scala
below-single-fiber-cycle: MAIN = BelowSingleFiberCycleDriver
below-single-fiber-cycle: EVALUATORS = DYNAMIC STATIC

local-fiber-cycle: APS = local-fiber-cycle.aps
local-fiber-cycle: SCALA = local-fiber-cycle-driver.scala
local-fiber-cycle: MAIN = LocalFiberCycleDriver
local-fiber-cycle: EVALUATORS = DYNAMIC STATIC

test-coll: APS = test-coll.aps
test-coll: SCALA = test-coll-driver.scala
test-coll: MAIN = TestCollDriver
test-coll: EVALUATORS = DYNAMIC STATIC

test-use-coll: APS = test-use-coll.aps
test-use-coll: SCALA = test-use-coll-driver.scala
test-use-coll: MAIN = TestUseCollDriver
test-use-coll: EVALUATORS = DYNAMIC STATIC

test-cycle: APS = test-cycle.aps
test-cycle: SCALA = test-cycle-driver.scala
test-cycle: MAIN = TestCycleDriver
test-cycle: EVALUATORS = DYNAMIC STATIC

use-global: APS = use-global.aps
use-global: SCALA = use-global-driver.scala
use-global: MAIN = UseGlobal
use-global: EVALUATORS = DYNAMIC STATIC

test-fields: APS = test-fields.aps
test-fields: SCALA = test-fields-driver.scala
test-fields: MAIN = TestFieldsDriver
test-fields: EVALUATORS = DYNAMIC STATIC

test-for: APS = test-for.aps
test-for: SCALA = test-for-driver.scala
test-for: MAIN = TestForDriver
test-for: EVALUATORS = DYNAMIC STATIC

test-for-patterns: APS = test-for-patterns.aps
test-for-patterns: SCALA = test-for-patterns-driver.scala
test-for-patterns: MAIN = TestForPatternsDriver
test-for-patterns: EVALUATORS = DYNAMIC STATIC

test-case-patterns: APS = test-case-patterns.aps
test-case-patterns: SCALA = test-case-patterns-driver.scala
test-case-patterns: MAIN = TestCasePatternsDriver
test-case-patterns: EVALUATORS = DYNAMIC STATIC

test-nested-patterns: APS = test-nested-patterns.aps
test-nested-patterns: SCALA = test-nested-patterns-driver.scala
test-nested-patterns: MAIN = TestNestedPatternsDriver
test-nested-patterns: EVALUATORS = DYNAMIC STATIC

test-finish: APS = test-finish.aps
test-finish: SCALA = finish-driver.scala
test-finish: MAIN = FinishDriver
test-finish: EVALUATORS = DYNAMIC STATIC
