/- Wrappers that compute in Lean's kernel as they stand. PartitionsP 5 = 7 and Divisors 12 = [1,2,3,4,6,12] do not:
`decide +kernel` fails to reduce them, so they need a proved evaluator. -/
import WolframNumberTheory
open WolframLanguage
set_option maxRecDepth 4000
example : PrimeQ 97 := by decide +kernel
example : EulerPhi 30 = 8 := by decide +kernel
example : DivisorSigma 1 28 = 56 := by decide +kernel
example : MoebiusMu 30 = -1 := by decide +kernel
example : LiouvilleLambda 12 = -1 := by decide +kernel
example : PrimeNu 60 = 3 := by decide +kernel
example : PrimeOmega 60 = 4 := by decide +kernel
example : PrimePi 30 = 10 := by decide +kernel
example : JacobiSymbol 2 15 = 1 := by decide +kernel
example : IntegerExponent 48 2 = 4 := by decide +kernel
example : SquareFreeQ 30 := by decide +kernel
example : PerfectNumberQ 28 := by decide +kernel
example : Factorial2 9 = 945 := by decide +kernel
example : Binomial 10 3 = 120 := by decide +kernel
example : Fibonacci 20 = 6765 := by decide +kernel
example : CatalanNumber 6 = 132 := by decide +kernel
example : Subfactorial 6 = 265 := by decide +kernel
example : StirlingS2 6 3 = 90 := by decide +kernel
example : BellB 6 = 203 := by decide +kernel
example : BernoulliB 4 = -1/30 := by decide +kernel
example : HarmonicNumber 4 = 25/12 := by decide +kernel
example : IntegerDigits 120 10 = [1,2,0] := by decide +kernel
example : PowerMod 3 5 7 = 5 := by decide +kernel
example : GCD 12 18 = 6 := by decide +kernel
