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

/-- The cube of 1 modulo d is 1 modulo 3d whenever d is a multiple of 3. -/
theorem cube_lift {p d : ℕ} (hp : 1 ≤ p) (hd : d ∣ p-1) (hd3 : 3 ∣ d) :
    p^3 ≡ 1 [MOD 3*d] := by
  obtain ⟨k,hk⟩ := hd
  obtain ⟨u, hu⟩ := hd3
  exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow 3 p hp)).mpr
    ⟨k * (3*(u*k)^2 + 3*u*k + 1), by
      rw [show p = d*k+1 by omega, hu, Nat.sub_eq_iff_eq_add (Nat.one_le_pow 3 _ (by omega))]
      ring⟩).symm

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

private theorem carry {W H K t r u : ℕ}
    (hH : H = 3*K) (hh : 0 < H)
    (he : 3*(W*H^2)*r+1 = (1+t*H)^3*(1+3*H*u)) :
    ∃ L : ℕ, L*H = u+t ∧
      (1+t*H)^3*L = W*r+2*t^2+8*K*t^3+H^2*t^4 := by
  have ha : W*H*r = (1+t*H)^3*u+t+H*t^2+H*K*t^3 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 3*H by positivity)
    rw [hH] at he ⊢
    linarith only [he]
  have hdiv : H ∣ u+t := by
    suffices h : H ∣ u+t+H*((3*t+3*t^2*H+t^3*H^2)*u+t^2+K*t^3) from
      (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr h
    exact ⟨W*r, by linarith only [ha]⟩
  obtain ⟨L,hL⟩ := hdiv
  refine ⟨L, by rw [mul_comm, hL], ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hh
  rw [hH] at hL ha ⊢
  linarith only [ha, congrArg (fun x => (1+t*(3*K))^3*x) hL]

private theorem small_carry {W H t r u L : ℕ}
    (hW : 0 < W) (h : 3*W ≤ H) (hh4 : 4 ≤ H) (ht : 2 ≤ t)
    (hr : r ≤ W*H^2+1) (hl : L*H = u+t)
    (he : 3*(W*H^2)*r+1 = (1+t*H)^3*(1+3*H*u)) :
    0 < L ∧ 3*t^3*L < 2*W := by
  have hh : 3 ≤ H := by omega
  have hL : 0 < L := Nat.pos_of_mul_pos_right (by omega : 0 < L*H)
  have hb : (1+t*H)^3*(1+3*H*u) ≤ (3*H+1)*(W^2*H^3) := by
    rw [← he]
    have h1 : 4 ≤ W*H := by nlinarith
    have h2 : 1 ≤ W*H^2 := by exact Nat.succ_le_of_lt (by positivity)
    nlinarith only [Nat.mul_le_mul_left (3*(W*H^2)) hr,
      Nat.mul_le_mul_left (W*H^2) h1, h2]
  have hu : 1 ≤ u := by
    have hh1 : 3*H+1 < 4*H := by omega
    have hh2 : 4*W^2 < H^2 := by nlinarith only [Nat.pow_le_pow_left h 2,hW]
    have hh3 : (t*H)^3 < (H*H)^3 := by
      have hn := Nat.mul_le_mul (Nat.pow_le_pow_left (show t*H ≤ 1+t*H by omega) 3)
        (show 1 ≤ 1+3*H*u by omega)
      linarith only [hn,hb,Nat.mul_lt_mul_of_pos_right hh1 (show 0 < W^2*H^3 by positivity),
        Nat.mul_lt_mul_of_pos_right hh2 (show 0 < H^4 by positivity)]
    have hth : t < H := by
      by_contra! ht0
      exact hh3.not_ge (Nat.pow_le_pow_left (Nat.mul_le_mul_right H ht0) 3)
    have hg : H ≤ L*H := by nlinarith
    omega
  have ht3 : t^3 ≤ W^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < H^3*(3*H+1) by positivity)
    have hn := Nat.mul_le_mul (Nat.pow_le_pow_left (show t*H ≤ 1+t*H by omega) 3)
      (show 3*H+1 ≤ 1+3*H*u by nlinarith)
    linarith only [hn,hb]
  have htw : t ≤ W := by
    nlinarith [show t^2 ≤ t^3 by nlinarith [Nat.zero_le (t^2)]]
  have hz : 2*L*H^2 ≤ 1+3*H*u := by
    have hg : H ≤ L*H := by nlinarith
    nlinarith [Nat.mul_le_mul_left H (show 2*(L*H) ≤ 3*u by omega)]
  have hb' : 2*t^3*L*H^5 < 4*W^2*H^4 := by
    have hn := Nat.mul_le_mul (Nat.pow_le_pow_left (show t*H ≤ 1+t*H by omega) 3) hz
    have hg : 3*H+1 < 4*H := by omega
    linarith only [hn,hb,Nat.mul_lt_mul_of_pos_right hg (show 0 < W^2*H^3 by positivity)]
  suffices hn : 3*t^3*L*(2*W*H^4) < 2*W*(2*W*H^4) from
    ⟨hL, Nat.lt_of_mul_lt_mul_right hn⟩
  linarith only [hb',Nat.mul_le_mul_left (2*t^3*L*H^4) h]

private theorem forbidden_carry {W H K t r L : ℕ}
    (hW : 0 < W) (hH : H=3*K) (hWK : W ∣ K) (hK : W ≤ K)
    (ht : 2 ≤ t) (hr : r+1=W*H^2 ∨ r=W*H^2+1)
    (hL : 0 < L) (hb : 3*t^3*L < 2*W)
    (he : (1+t*H)^3*L = W*r+2*t^2+8*K*t^3+H^2*t^4) : False := by
  have h3 : 3*t^3 < 2*W := by
    have hh := Nat.mul_le_mul_left (3*t^3) (show 1 ≤ L by omega)
    omega
  have h2 : 2*t^2 < W := by
    linarith only [h3,Nat.mul_le_mul_left (t^2) ht, hW]
  have hl : L < W := by
    have hn := Nat.mul_le_mul_right L (Nat.pow_le_pow_left ht 3)
    linarith only [hb,hn,hW]
  have hmK := Nat.modEq_zero_iff_dvd.mpr hWK
  have hmH : H ≡ 0 [MOD W] := by simpa [hH] using hmK.mul_left 3
  have hm1 : 1+t*H ≡ 1 [MOD W] := by simpa using (hmH.mul_left t).add_left 1
  have hm2 : W*r ≡ 0 [MOD W] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have hEq : L = 2*t^2 := by
    apply Nat.ModEq.eq_of_lt_of_lt _ hl h2
    have hleft : (1+t*H)^3*L ≡ L [MOD W] := by simpa using (hm1.pow 3).mul_right L
    apply hleft.symm.trans
    rw [he]
    simpa using (((hm2.add_right (2*t^2)).add ((hmK.mul_left 8).mul_right (t^3))).add
      ((hmH.pow 2).mul_right (t^4)))
  rw [hEq,hH] at he
  have hExact : W*r = 10*K*t^3 + H^2*(5*t^4+2*H*t^5) := by
    rw [hH]
    linarith only [he]
  have hhi : 10*K*t^3 + W < H^2 := by
    rw [hH]
    nlinarith only [Nat.mul_lt_mul_of_pos_left h3 (by omega : 0 < K),
      Nat.mul_le_mul_left K hK, hK, hW, show 1 ≤ K by omega]
  have hlo : W < 10*K*t^3 := by
    linarith only [Nat.mul_le_mul_left K (Nat.pow_le_pow_left ht 3),hK,hW]
  have hm : W*r ≡ 10*K*t^3 [MOD H^2] := by
    rw [hExact]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  have hw : W*(W*H^2) ≡ 0 [MOD H^2] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  rcases hr with hr|hr
  · have hh : 10*K*t^3 + W ≡ 0 [MOD H^2] := by
      apply (hm.symm.add_right W).trans
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, hr]
      exact hw
    have := hh.eq_of_lt_of_lt hhi (by omega)
    omega
  · have hh : 10*K*t^3 ≡ W [MOD H^2] := by
      apply hm.symm.trans
      rw [hr, Nat.mul_succ]
      simpa using hw.add_right W
    have := hh.eq_of_lt_of_lt (by omega) (by omega)
    omega

/-- A two-sided obstruction for an entire arithmetic progression.
Neither the putative cube divisor's root nor the step H need be prime. -/
theorem forbidden_progression {W H t r : ℕ}
    (hW : 0 < W) (hH : 4 ≤ H) (hd : 3*W ∣ H)
    (ht : 2 ≤ t) (hr : r+1=W*H^2 ∨ r=W*H^2+1) :
    ¬ (1+t*H)^3 ∣ 3*(W*H^2)*r+1 := by
  rintro ⟨z,hz⟩
  have hz1 : 1 ≤ z := by
    by_contra! h
    rw [show z=0 by omega,mul_zero] at hz
    omega
  have hp : (1+t*H)^3 ≡ 1 [MOD 3*H] :=
    cube_lift (by omega) (by rw [Nat.add_sub_cancel_left]; exact dvd_mul_left _ _)
      (dvd_trans (dvd_mul_right 3 W) hd)
  have hm : 1 ≡ z [MOD 3*H] := by
    have hh : 1 ≡ 3*(W*H^2)*r+1 [MOD 3*H] :=
      (Nat.modEq_iff_dvd' (by omega)).mpr (by rw [Nat.add_sub_cancel]; exact ⟨W*H*r,by ring⟩)
    rw [hz] at hh
    simpa using hh.trans (hp.mul_right z)
  obtain ⟨u,rfl⟩ := (Nat.modEq_iff_exists_eq_add hz1).mp hm
  obtain ⟨a,ha⟩ := hd
  rw [mul_assoc] at ha
  obtain ⟨L,hl,he⟩ := carry ha (by omega) hz
  have hk := Nat.le_of_dvd (show 0 < W*a by omega) (dvd_mul_right W a)
  obtain ⟨hL,hb⟩ := small_carry hW (by omega) hH ht (by omega) hl hz
  exact forbidden_carry hW ha (dvd_mul_right W a) hk ht hr hL hb he

/-- For every odd e = 2m+1 ≥ 9, all exponents j with 3^j dividing p−1
satisfy 6j < e if a signed factor at e absorbs p³. -/
theorem factor_height {p m j r : ℕ} (hm : 4 ≤ m) (hp : 1 < p)
    (heven : 2 ∣ p-1) (hj : 3^j ∣ p-1)
    (hr : r+1=3^m ∨ r=3^m+1) (hc : p^3 ∣ 3*3^m*r+1) :
    6*j < 2*m+1 := by
  by_contra! h
  let b := m/3+1
  have hb : 2 ≤ b := by omega
  have hbm : 2*b ≤ m := by omega
  have hbj : b ≤ j := by omega
  obtain ⟨t,ht⟩ := dvd_trans (pow_dvd_pow 3 hbj) hj
  have hodd : 3^b % 2 = 1 := by
    simpa [Nat.ModEq] using (show 3 ≡ 1 [MOD 2] by decide).pow b
  have ht2 : 2 ≤ t := by
    by_contra! hh
    rcases (show t=0 ∨ t=1 by omega) with h0|h1
    · rw [h0,mul_zero] at ht
      omega
    · rw [h1,mul_one] at ht
      omega
  have hH : 4 ≤ 3^b := by
    exact le_trans (by decide : 4 ≤ 3^2) (Nat.pow_le_pow_right (by decide) hb)
  have hd : 3*3^(m-2*b) ∣ 3^b := by
    rw [← pow_succ']
    exact pow_dvd_pow 3 (by omega)
  have hx : 3^m = 3^(m-2*b)*(3^b)^2 := by
    rw [← pow_mul, ← pow_add, Nat.mul_comm b 2, Nat.sub_add_cancel hbm]
  rw [hx] at hr hc
  rw [show p=1+t*3^b by rw [mul_comm t]; omega] at hc
  exact forbidden_progression (by positivity) hH hd ht2 hr hc

/-- The cubic congruence in base three excludes every order 6e for odd e ≥ 9
whenever 3^j divides p−1 and e ≤ 6j. -/
theorem order_height {p m j : ℕ} (hp : p.Prime) (hm : 4 ≤ m)
    (hd : 6*(2*m+1) ∣ p-1) (ho : ExactOrder p (6*(2*m+1)))
    (hw : 3^(p-1) ≡ 1 [MOD p^3]) (hj : 3^j ∣ p-1) :
    6*j < 2*m+1 := by
  have hp7 : 7 ≤ p := by
    have := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) hd
    omega
  have hx : 3 ≤ 3^m := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ m by omega)
  obtain ⟨r,hr,hc⟩ := select hp hp7 rfl hx
    (by rw [pow_succ', Nat.mul_comm 2 m, pow_mul]) hd ho hw
  exact factor_height hm hp.one_lt
    (dvd_trans (dvd_mul_of_dvd_left (by decide : 2 ∣ 6) _) hd) hj hr hc

end SplitThree
