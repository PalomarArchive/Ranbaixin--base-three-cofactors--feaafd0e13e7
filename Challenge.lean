module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Int.ModEq

/-!
# A progression obstruction for cubes dividing base-three Aurifeuillean factors

The argument uses the first two carries of an integral factorization.
The order application gives a strict upper bound on v₃(p−1).
-/

@[expose] public section

namespace SplitThree

/-- Elementary specification of the order of 3 modulo p. -/
def ExactOrder (p d : ℕ) : Prop :=
  0 < d ∧ 3^d ≡ 1 [MOD p] ∧
    ∀ i : ℕ, 0 < i → i < d → ¬ 3^i ≡ 1 [MOD p]

/-- A two-sided obstruction for an entire arithmetic progression.
Neither the putative cube divisor's root nor the step H need be prime. -/
theorem forbidden_progression {W H t r : ℕ}
    (hW : 0 < W) (hH : 4 ≤ H) (hd : 3*W ∣ H)
    (ht : 2 ≤ t) (hr : r+1=W*H^2 ∨ r=W*H^2+1) :
    ¬ (1+t*H)^3 ∣ 3*(W*H^2)*r+1 := by
  sorry

/-- For every odd e = 2m+1 ≥ 9, all exponents j with 3^j dividing p−1
satisfy 6j < e if a signed factor at e absorbs p³. -/
theorem factor_height {p m j r : ℕ} (hm : 4 ≤ m) (hp : 1 < p)
    (heven : 2 ∣ p-1) (hj : 3^j ∣ p-1)
    (hr : r+1=3^m ∨ r=3^m+1) (hc : p^3 ∣ 3*3^m*r+1) :
    6*j < 2*m+1 := by
  sorry

/-- The cubic congruence in base three excludes every order 6e for odd e ≥ 9
whenever 3^j divides p−1 and e ≤ 6j. -/
theorem order_height {p m j : ℕ} (hp : p.Prime) (hm : 4 ≤ m)
    (hd : 6*(2*m+1) ∣ p-1) (ho : ExactOrder p (6*(2*m+1)))
    (hw : 3^(p-1) ≡ 1 [MOD p^3]) (hj : 3^j ∣ p-1) :
    6*j < 2*m+1 := by
  sorry

end SplitThree
