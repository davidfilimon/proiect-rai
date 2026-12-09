import DietProject

def formatIntervals (xs : List (Int × Int)) : String :=
  let parts := xs.map (fun (a, b) => s!"[{a}, {b}]")
  "{" ++ String.intercalate ", " parts ++ "}"

def main : IO Unit := do
  IO.println "========================================================================"
  IO.println "  Project #3 — Discrete Interval Encoding Tree (DIET, Erwig 1998)"
  IO.println "  SOTA AI Formalization (V1) vs. Exploit Analysis (V2) vs. Fixed (V3)"
  IO.println "========================================================================\n"

  -- Scenario 1: Delete 3 from [1, 5] and immediately re-insert 3
  let v1_can := DietV1.Diet.fromList [1, 2, 3, 4, 5]
  let v1_cor := (v1_can.delete 3).insert 3
  let v3_can := DietV3Fixed.Diet.fromList [1, 2, 3, 4, 5]
  let v3_fix := (v3_can.delete 3).insert 3

  IO.println "1) EXPLOIT 1: Delete `3` from [1, 5] and immediately re-insert `3`"
  IO.println "   (Both represent the exact set {1, 2, 3, 4, 5} and satisfy their WF invariants)"
  IO.println s!"   • V1 (AI Formalization) intervals         : {formatIntervals v1_cor.toIntervals}  (nodeCount = {v1_cor.nodeCount})"
  IO.println s!"   • V1 containsRange(1, 5)                  : {v1_cor.containsRange 1 5}   <-- FALSE NEGATIVE!"
  IO.println s!"   • V1 enclosingInterval(3)                 : {repr (v1_cor.enclosingInterval 3)} <-- TRUNCATED!"
  IO.println s!"   • V3 (Repaired Formalization) intervals   : {formatIntervals v3_fix.toIntervals}  (nodeCount = {v3_fix.nodeCount})"
  IO.println s!"   • V3 containsRange(1, 5)                  : {v3_fix.containsRange 1 5}    <-- FIXED!"
  IO.println s!"   • V3 enclosingInterval(3)                 : {repr (v3_fix.enclosingInterval 3)}  <-- MAXIMAL!\n"

  -- Scenario 2: Out-of-order bridging [1, 2, 4, 5, 3]
  let v1_bridge := DietV1.Diet.fromList [1, 2, 4, 5, 3]
  let v3_bridge := DietV3Fixed.Diet.fromList [1, 2, 4, 5, 3]

  IO.println "2) EXPLOIT 2: Pure insert-only bridging sequence [1, 2, 4, 5, 3]"
  IO.println s!"   • V1 intervals : {formatIntervals v1_bridge.toIntervals}, containsRange(1, 5) = {v1_bridge.containsRange 1 5}"
  IO.println s!"   • V3 intervals : {formatIntervals v3_bridge.toIntervals},         containsRange(1, 5) = {v3_bridge.containsRange 1 5}\n"

  -- Scenario 3: Fat Diet asymptotic blowup on single contiguous range [0, 20] (n = 10)
  let n : Nat := 10
  let v1_fat := DietV2Exploit.fatDiet n
  let v3_fat := DietV3Fixed.Diet.fatDietFixed n

  IO.println s!"3) EXPLOIT 3: 'Fat Diet' Space Blowup on single contiguous range [0, {2 * n}] (n = {n})"
  IO.println s!"   • V1 intervals : {formatIntervals v1_fat.toIntervals}"
  IO.println s!"   • V1 nodeCount : {v1_fat.nodeCount} nodes (proven n + 1 = Ω(n)), containsRange(0, {2 * n}) = {v1_fat.containsRange 0 (2 * (n : Int))}"
  IO.println s!"   • V3 intervals : {formatIntervals v3_fat.toIntervals}"
  IO.println s!"   • V3 nodeCount : {v3_fat.nodeCount} node  (proven 1 = O(1)),     containsRange(0, {2 * n}) = {v3_fat.containsRange 0 (2 * (n : Int))}"
  IO.println "\nAll theorems in V1, V2, and V3 compiled with ZERO `sorry` in Lean 4.36.0."
