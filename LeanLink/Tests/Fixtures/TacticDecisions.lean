import Lean

namespace BridgeExercise

theorem kernelDecision : (List.range 12).reverse.reverse = List.range 12 := by decide +kernel

theorem nativeDecision : (List.range 12).reverse.reverse = List.range 12 := by native_decide

theorem bitDecision (x y : BitVec 8) : x ^^^ y ^^^ x = y := by bv_decide

theorem bitNormalization (x : BitVec 4) : x &&& x = x := by bv_normalize

end BridgeExercise
