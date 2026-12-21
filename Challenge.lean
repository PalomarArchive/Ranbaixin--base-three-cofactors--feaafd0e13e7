module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Int.ModEq

/-!
# Cofactors of the base-three Aurifeuillean factors

A local calculation at 3 gives a strengthened restriction for the congruence
in MathOverflow 516909 when the multiplicative order is six times an odd integer.
For order 6·3^k, k ≥ 2, the cofactor is at least three times the order plus one.
No claim about existence of such primes is made.
-/

@[expose] public section

namespace SplitThree

/-- Elementary specification of the order of 3 modulo p. -/
def ExactOrder (p d : ℕ) : Prop :=
  0 < d ∧ 3^d ≡ 1 [MOD p] ∧
    ∀ i : ℕ, 0 < i → i < d → ¬ 3^i ≡ 1 [MOD p]

/-- Both factors 3x(x±1)+1 with x a positive power of 3 avoid all cubes. -/
theorem no_cube {x r m : ℕ} (hx : x = 3^m) (hx3 : 3 ≤ x)
    (hr : r+1=x ∨ r=x+1) (y : ℕ) : 3*x*r+1 ≠ y^3 := by
  sorry

/-- Every residual factor is 1 modulo 3d and greater than 1. -/
theorem residual {x r m p d z : ℕ} (hx : x = 3^m) (hx3 : 3 ≤ x)
    (hr : r+1=x ∨ r=x+1) (hp : 1 ≤ p) (hd : d ∣ p-1)
    (hd3 : 3 ∣ d) (hdx : d ∣ x*r) (hz : 3*x*r+1 = p^3*z) :
    z ≡ 1 [MOD 3*d] ∧ 3*d+1 ≤ z := by
  sorry

/-- Congruence and size of the cofactor for any odd e=2m+1 greater than 1.
The full split factor is used here, including any contributions of smaller orders. -/
theorem cofactor {p m j : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hd : 6*(2*m+1) ∣ p-1) (ho : ExactOrder p (6*(2*m+1)))
    (hw : 3^(p-1) ≡ 1 [MOD p^3]) (hj : 0 < j) (hjm : j ≤ m)
    (hjp : 2*3^j ∣ p-1) :
    ∃ r z : ℕ, (r+1=3^m ∨ r=3^m+1) ∧ 3*3^m*r+1 = p^3*z ∧
      z ≡ 1 [MOD 6*3^j] ∧ 6*3^j+1 ≤ z := by
  sorry

/-- For d=6·3^k with k≥2 the selected factor has a remaining cofactor at least 3d+1. -/
theorem prime_power_bound {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hd : 6*3^k ∣ p-1) (ho : ExactOrder p (6*3^k))
    (hw : 3^(p-1) ≡ 1 [MOD p^3]) :
    (18*3^k+1)*p^3 ≤ 3^(3^k)+3^((3^k+1)/2)+1 := by
  sorry

end SplitThree
