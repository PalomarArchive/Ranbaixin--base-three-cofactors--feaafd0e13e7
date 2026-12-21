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

/-- Any cube in the residue class 1 modulo 3^(m+1) has root 1 modulo 3^m. -/
theorem cube_root {y m : ℕ} (hy : 1 ≤ y) (hc : 3 * 3^m ∣ y^3-1) :
    3^m ∣ y-1 := by
  have h3 : 3 ∣ y^3 - 1 := dvd_trans (dvd_mul_right 3 _) hc
  have hc3 : y^3 % 3 = 1 := ((Nat.modEq_iff_dvd' (Nat.one_le_pow 3 y hy)).mpr h3).symm
  rw [Nat.pow_mod] at hc3
  have h1 : y % 3 = 1 := by
    rcases (show y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 by omega) with h|h|h <;>
      simp [h] at hc3 ⊢
  obtain ⟨u, rfl⟩ : ∃ u : ℕ, y = 3*u+1 := ⟨y/3, by omega⟩
  rw [show (3*u+1)^3 = 3*(3*u*(3*u^2+3*u+1))+1 by ring, Nat.add_sub_cancel] at hc
  have hcop : Nat.Coprime 3 (3*u^2+3*u+1) :=
    Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  simpa using (hcop.pow_left m).dvd_of_dvd_mul_right
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hc)

/-- Both factors 3x(x±1)+1 with x a positive power of 3 avoid all cubes. -/
theorem no_cube {x r m : ℕ} (hx : x = 3^m) (hx3 : 3 ≤ x)
    (hr : r+1=x ∨ r=x+1) (y : ℕ) : 3*x*r+1 ≠ y^3 := by
  intro he
  have hy : 1 < y := by
    by_contra! hle
    nlinarith [Nat.pow_le_pow_left hle 3, show 2 ≤ r by omega]
  have hdiv : 3 * 3^m ∣ y^3-1 := by rw [← he, Nat.add_sub_cancel, ← hx]; exact dvd_mul_right _ _
  have hxy : x+1 ≤ y := by
    have := Nat.le_of_dvd (by omega : 0 < y-1) (cube_root hy.le hdiv)
    omega
  nlinarith [Nat.pow_le_pow_left hxy 3,
    Nat.mul_le_mul_left (3*x) (by omega : r ≤ x+1), show 0 < x^3 by positivity]

/-- The cube of 1 modulo d is 1 modulo 3d whenever d is a multiple of 3. -/
theorem cube_lift {p d : ℕ} (hp : 1 ≤ p) (hd : d ∣ p-1) (hd3 : 3 ∣ d) :
    p^3 ≡ 1 [MOD 3*d] := by
  obtain ⟨k,hk⟩ := hd
  obtain ⟨u, hu⟩ := hd3
  exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow 3 p hp)).mpr
    ⟨k * (3*(u*k)^2 + 3*u*k + 1), by
      rw [show p = d*k+1 by omega, hu, Nat.sub_eq_iff_eq_add (Nat.one_le_pow 3 _ (by omega))]
      ring⟩).symm

/-- Every residual factor is 1 modulo 3d and greater than 1. -/
theorem residual {x r m p d z : ℕ} (hx : x = 3^m) (hx3 : 3 ≤ x)
    (hr : r+1=x ∨ r=x+1) (hp : 1 ≤ p) (hd : d ∣ p-1)
    (hd3 : 3 ∣ d) (hdx : d ∣ x*r) (hz : 3*x*r+1 = p^3*z) :
    z ≡ 1 [MOD 3*d] ∧ 3*d+1 ≤ z := by
  have hb : 1 ≡ 3*x*r+1 [MOD 3*d] :=
    (Nat.modEq_iff_dvd' (by omega)).mpr
      (by simpa [mul_assoc] using Nat.mul_dvd_mul_left 3 hdx)
  have hz1 : 1 ≡ z [MOD 3*d] := by
    simpa using hb.trans (show 3*x*r+1 ≡ 1*z [MOD 3*d] from
      hz.symm ▸ (cube_lift hp hd hd3).mul_right z)
  have hzgt : 1 < z := by
    rcases (show z = 0 ∨ z = 1 ∨ 1 < z by omega) with h|h|h
    · simp [h] at hz
    · exact False.elim (no_cube hx hx3 hr p (by simpa [h] using hz))
    · exact h
  exact ⟨hz1.symm, by simpa [add_comm] using hz1.add_le_of_lt hzgt⟩

private theorem geom {y p : ℕ} (hy : 1 ≤ y) (hm : y ≡ 1 [MOD p]) (k : ℕ) :
    ∃ z, y^k = (y-1)*z + 1 ∧ z ≡ k [MOD p] := by
  induction k with
  | zero => exact ⟨0, by simp, Nat.ModEq.refl _⟩
  | succ k ih =>
    obtain ⟨z,hz,hmz⟩ := ih
    exact ⟨y*z+1, by rw [pow_succ, hz]; nlinarith [Nat.sub_add_cancel hy],
      by simpa using (hm.mul hmz).add_right 1⟩

private theorem cancel {a b p : ℕ} (hp : p.Prime) (ha : ¬p ∣ a)
    (h : p^3 ∣ a*b) : p^3 ∣ b :=
  ((hp.coprime_iff_not_dvd.mpr ha).pow_left 3).dvd_of_dvd_mul_left h

/-- Prime powers in the Fermat congruence descend to any period dividing p−1. -/
theorem descend {p d : ℕ} (hp : p.Prime) (hd : d ∣ p-1)
    (ho : 3^d ≡ 1 [MOD p]) (hw : 3^(p-1) ≡ 1 [MOD p^3]) :
    p^3 ∣ 3^d-1 := by
  obtain ⟨k,hk⟩ := hd
  obtain ⟨z,hz,hm⟩ := geom (Nat.one_le_pow _ _ (by decide)) ho k
  have hn : ¬p ∣ z := fun h => by
    have := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega)
      (show p ∣ p-1 from hk.symm ▸ dvd_mul_of_dvd_right ((hm.dvd_iff dvd_rfl).mp h) d)
    exact (Nat.sub_lt hp.pos (by decide)).not_ge this
  rw [hk, pow_mul, hz, Nat.add_modEq_right_iff] at hw
  exact cancel hp hn (by rwa [mul_comm])

private theorem factor {x e : ℕ} (hx : 1 ≤ x) (he : 3^e=3*x^2) :
    3^(6*e)-1 = (3^(3*e)-1)*((3^e+1)*((3*x*(x-1)+1)*(3*x*(x+1)+1))) := by
  rw [Nat.mul_comm 6 e, Nat.mul_comm 3 e, pow_mul, pow_mul, he]
  have hp : 1 ≤ 3*x^2 := by have := Nat.one_le_pow 2 x hx; omega
  zify [hx, Nat.one_le_pow 6 _ hp, Nat.one_le_pow 3 _ hp]
  ring

/-- Elementary specification of the order of 3 modulo p. -/
def ExactOrder (p d : ℕ) : Prop :=
  0 < d ∧ 3^d ≡ 1 [MOD p] ∧
    ∀ i : ℕ, 0 < i → i < d → ¬ 3^i ≡ 1 [MOD p]

/-- A cubic Mirimanoff divisor lies wholly in one of the two factors. -/
theorem select {p e x m : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hx : x=3^m) (hx3 : 3 ≤ x) (he : 3^e=3*x^2) (hd : 6*e ∣ p-1)
    (ho : ExactOrder p (6*e)) (hw : 3^(p-1) ≡ 1 [MOD p^3]) :
    ∃ r, (r+1=x ∨ r=x+1) ∧ p^3 ∣ 3*x*r+1 := by
  obtain ⟨he0, hperiod, hmin⟩ := ho
  have ht (j : ℕ) (hj : 0 < j) (hlt : j < 6*e) : ¬p ∣ 3^j-1 :=
    fun h => hmin j hj hlt
      (((Nat.modEq_iff_dvd' (Nat.one_le_pow j 3 (by decide))).mpr h).symm)
  have ha : ¬p ∣ 3^e+1 := fun h =>
    ht (2*e) (by omega) (by omega) (dvd_trans h
      ⟨3^e-1, by
        rw [Nat.mul_comm 2 e, pow_mul]
        zify [Nat.one_le_pow e 3 (by decide), Nat.one_le_pow 2 _ (Nat.one_le_pow e 3 (by decide))]
        ring⟩)
  have h := descend hp hd hperiod hw
  rw [factor (by omega : 1 ≤ x) he] at h
  have hh := cancel hp ha (cancel hp (ht (3*e) (by omega) (by omega)) h)
  have h0 : ¬p ∣ 6*x := by
    rw [hx, hp.dvd_mul]
    exact fun hbad => hbad.elim
      (fun h6 => by have := Nat.le_of_dvd (by decide : 0 < 6) h6; omega)
      (fun h3 => by have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h3); omega)
  have hdiff : 3*x*(x+1)+1 = 3*x*(x-1)+1 + 6*x := by
    zify [show 1 ≤ x by omega]
    ring
  exact (Classical.em (p ∣ 3*x*(x-1)+1)).elim
    (fun hminus => ⟨x-1, Or.inl (by omega), cancel hp
      (show ¬p ∣ 3*x*(x+1)+1 by rwa [hdiff, ← Nat.dvd_add_iff_right hminus])
      (by rwa [mul_comm])⟩)
    (fun hminus => ⟨x+1, Or.inr rfl, cancel hp hminus hh⟩)

private theorem odd_three (m : ℕ) : 3^m % 2 = 1 := by
  simpa [Nat.ModEq] using (show 3 ≡ 1 [MOD 2] by decide).pow m

/-- Congruence and size of the cofactor for any odd e=2m+1 greater than 1.
The full split factor is used here, including any contributions of smaller orders. -/
theorem cofactor {p m j : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hd : 6*(2*m+1) ∣ p-1) (ho : ExactOrder p (6*(2*m+1)))
    (hw : 3^(p-1) ≡ 1 [MOD p^3]) (hj : 0 < j) (hjm : j ≤ m)
    (hjp : 2*3^j ∣ p-1) :
    ∃ r z : ℕ, (r+1=3^m ∨ r=3^m+1) ∧ 3*3^m*r+1 = p^3*z ∧
      z ≡ 1 [MOD 6*3^j] ∧ 6*3^j+1 ≤ z := by
  have hp7 : 7 ≤ p := by
    have := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) hd
    omega
  have hx : 3 ≤ 3^m := by simpa using Nat.pow_le_pow_right (by decide : 0 < 3) hm
  obtain ⟨r,hr,z,hz⟩ := select hp hp7 rfl hx
    (by rw [pow_succ', Nat.mul_comm 2 m, pow_mul]) hd ho hw
  have hd3 : 3 ∣ 2*3^j := dvd_mul_of_dvd_right (dvd_pow_self _ hj.ne') _
  have hdx : 2*3^j ∣ 3^m*r := by
    rw [mul_comm 2]
    exact mul_dvd_mul (pow_dvd_pow _ hjm) (by have := odd_three m; omega)
  exact ⟨r,z,hr,hz,by
    simpa [← mul_assoc] using residual rfl hx hr hp.one_le hjp hd3 hdx hz⟩

private theorem power_bound {k : ℕ} (hk : 2 ≤ k) : 2*(k+1)+1 ≤ 3^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ]; omega

/-- For d=6·3^k with k≥2 the selected factor has a remaining cofactor at least 3d+1. -/
theorem prime_power_bound {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hd : 6*3^k ∣ p-1) (ho : ExactOrder p (6*3^k))
    (hw : 3^(p-1) ≡ 1 [MOD p^3]) :
    (18*3^k+1)*p^3 ≤ 3^(3^k)+3^((3^k+1)/2)+1 := by
  let m := 3^k/2
  have hm : k+1 ≤ m := by have := power_bound hk; omega
  have he : 3^k=2*m+1 := by have := odd_three k; omega
  obtain ⟨r,z,hr,hz,_,hle⟩ := cofactor hp (by omega : 0 < m)
    (by rwa [← he]) (by rwa [← he]) hw (Nat.succ_pos k) hm
    (by rwa [pow_succ', ← mul_assoc])
  rw [pow_succ', ← mul_assoc] at hle
  have hA : 3^(3^k)+3^((3^k+1)/2)+1 = 3*3^m*(3^m+1)+1 := by
    rw [show (3^k+1)/2 = m+1 by omega, he, pow_succ', Nat.mul_comm 2 m, pow_mul, pow_succ']
    ring
  exact calc
    (18*3^k+1)*p^3 ≤ z*p^3 := Nat.mul_le_mul_right _ hle
    _ = 3*3^m*r+1 := by rw [mul_comm, ← hz]
    _ ≤ 3*3^m*(3^m+1)+1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    _ = _ := hA.symm

end SplitThree
