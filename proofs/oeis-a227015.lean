import OMAStatements.S_oeis_a227015

import Mathlib

/-!
# OEIS A227015: harmonic means of cubic blocks, recurrence from n > 10

The moment bounds for harmonic means (as in the upstream proof of A227013) give 2a(n) = 2n^3 - n^2 + n + 2 + 2 floor(n/4) for n >= 4.
-/

namespace A227015Corrected
open OMA.S_oeis_a227015 PowerSeries


def hmV (L : ℕ) : ℚ := ((L : ℚ)^2 - 1)/12
def hmW (L : ℕ) : ℚ := (((L : ℚ)^2-1)*(3*(L:ℚ)^2-7))/240
def hmR (L : ℕ) : ℚ := ((L : ℚ)-1)/2

theorem centered_squares_aux (L : ℕ) (h : ℚ) :
    ∑ i ∈ Finset.range L, ((i : ℚ) - h)^2 =
      (L : ℚ)*((L:ℚ)-1)*(2*L-1)/6 - h*L*(L-1) + L*h^2 := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

theorem centered_squares (L : ℕ) :
    ∑ i ∈ Finset.range L, ((i : ℚ) - hmR L)^2 = L * hmV L := by
  rw [centered_squares_aux, hmV, hmR]
  ring

theorem double_recip (m t : ℚ) (hp : 0 < m+t) (hn : 0 < m-t) :
    1/(m+t) + 1/(m-t) = 2 * (m/(m^2-t^2)) := by
  rw [div_add_div 1 1 hp.ne' hn.ne', ← mul_div_assoc,
    show m^2-t^2 = (m+t)*(m-t) by ring]
  congr 1
  ring

theorem paired (L : ℕ) (hL : 2 ≤ L) (m : ℚ) (hm : hmR L < m) :
    (∑ i ∈ Finset.range L, (1:ℚ)/(m + ((i:ℚ)-hmR L))) =
      ∑ i ∈ Finset.range L, m/(m^2-((i:ℚ)-hmR L)^2) := by
  have hl' : 1 ≤ L := by omega
  have hr := Finset.sum_range_reflect (fun i : ℕ => (1:ℚ)/(m + ((i:ℚ)-hmR L))) L
  have symm : (∑ i ∈ Finset.range L, (1:ℚ)/(m - ((i:ℚ)-hmR L))) =
      ∑ i ∈ Finset.range L, (1:ℚ)/(m + ((i:ℚ)-hmR L)) := by
    rw [← hr]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ L-1 := by have := Finset.mem_range.mp hi; omega
    rw [Nat.cast_sub hi', Nat.cast_sub hl']
    unfold hmR
    push_cast
    ring
  have term : (∑ i ∈ Finset.range L,
      ((1:ℚ)/(m+((i:ℚ)-hmR L)) + 1/(m-((i:ℚ)-hmR L)))) =
      2 * ∑ i ∈ Finset.range L, m/(m^2-((i:ℚ)-hmR L)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hh : (i:ℚ) ≤ (L:ℚ)-1 := by
      have hb := Finset.mem_range.mp hi
      have hcast : (i:ℚ)+1 ≤ L := by exact_mod_cast hb
      linarith
    apply double_recip
    · have : (0:ℚ) ≤ i := by positivity
      linarith
    · unfold hmR at *
      linarith
  rw [Finset.sum_add_distrib, symm] at term
  linarith

theorem centered_fourth_aux (L : ℕ) (h : ℚ) :
    (∑ i ∈ Finset.range L, ((i : ℚ)-h)^4) =
      (L : ℚ)*(L-1)*(2*L-1)*(3*L^2-3*L-1)/30
      - h*L^2*(L-1)^2 + h^2*L*(L-1)*(2*L-1) - 2*h^3*L*(L-1) + L*h^4 := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

theorem centered_fourth (L : ℕ) :
    (∑ i ∈ Finset.range L, ((i : ℚ)-hmR L)^4) = L * hmW L := by
  rw [centered_fourth_aux, hmW, hmR]
  ring

theorem expandTerm (m x : ℚ) (hm : 0 < m) (hx : 0 < m^2-x^2) :
    m*(m/(m^2-x^2)) = 1 + x^2/m^2 + x^4/(m^2*(m^2-x^2)) := by
  let d := m^2-x^2
  change m*(m/d) = 1 + x^2/m^2 + x^4/(m^2*d)
  have hd : d ≠ 0 := hx.ne'
  have hm' : m^2 ≠ 0 := pow_ne_zero _ hm.ne'
  have hmd := mul_ne_zero hm' hd
  have hleft : m*m/d = (m*m*m^2)/(m^2*d) := by
    apply (div_eq_div_iff hd hmd).mpr
    ring
  have hright : x^2*d/(m^2*d) = x^2/m^2 := by
    apply (div_eq_div_iff hmd hm').mpr
    ring
  rw [← mul_div_assoc, hleft, ← hright, ← div_self hmd]
  rw [← add_div, ← add_div]
  congr 1
  dsimp [d]
  ring

/-- Bounds on the harmonic mean using the second and hmW central moments. -/
theorem hm_bounds (L : ℕ) (hL : 2 ≤ L) (m : ℚ) (hm : hmR L < m) :
    let S := ∑ i ∈ Finset.range L, (1 : ℚ)/(m+((i : ℚ)-hmR L))
    m/(1 + hmV L/m^2 + hmW L/(m^2*(m^2-(hmR L)^2))) ≤ (L : ℚ)/S ∧
    (L : ℚ)/S ≤ m/(1 + hmV L/m^2 + hmW L/m^4) := by
  let t (i : ℕ) : ℚ := (i : ℚ)-hmR L
  let d (i : ℕ) : ℚ := m^2-(t i)^2
  let h := hmR L
  let S := ∑ i ∈ Finset.range L, (1 : ℚ)/(m+t i)
  have hl : (2 : ℚ) ≤ L := by exact_mod_cast hL
  have hh : 0 < h := by dsimp [h,hmR]; linarith
  have hm0 : 0 < m := lt_trans hh hm
  have m2 : 0 < m^2 := by positivity
  have bottom : 0 < m^2-h^2 := by nlinarith [mul_pos (sub_pos.mpr hm) (show 0 < m+h by linarith)]
  have sqbound (i : ℕ) (hi : i ∈ Finset.range L) : (t i)^2 ≤ h^2 := by
    have hi1 : (i:ℚ)+1 ≤ L := by exact_mod_cast (Finset.mem_range.mp hi)
    have hi0 : 0 ≤ (i:ℚ) := by positivity
    have he : -h ≤ t i ∧ t i ≤ h := by dsimp [t,h,hmR]; constructor <;> linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr he.2) (show 0 ≤ h+t i by linarith [he.1])]
  have den (i : ℕ) (hi : i ∈ Finset.range L) : 0 < d i := by
    dsimp [d]; linarith [sqbound i hi]
  have Spos : 0 < S := by
    apply Finset.sum_pos
    · intro i _
      have hi : 0 ≤ (i:ℚ) := by positivity
      apply div_pos (by norm_num)
      dsimp [t]
      linarith
    · exact ⟨0, Finset.mem_range.mpr (by omega)⟩
  have posV : 0 ≤ hmV L := by unfold hmV; nlinarith [sq_nonneg ((L:ℚ)-2)]
  have posW : 0 ≤ hmW L := by
    unfold hmW
    apply div_nonneg _ (by norm_num)
    exact mul_nonneg (by nlinarith [sq_nonneg ((L:ℚ)-2)]) (by nlinarith [sq_nonneg ((L:ℚ)-2)])
  have momentSum (D : ℚ) :
      (∑ i ∈ Finset.range L, (1 + (t i)^2/m^2 + (t i)^4/D)) =
        (L:ℚ)*(1 + hmV L/m^2 + hmW L/D) := by
    have factor (f : ℕ → ℚ) (y : ℚ) :
        (∑ i ∈ Finset.range L, f i/y) = (∑ i ∈ Finset.range L, f i)/y := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, factor, factor]
    change (∑ _i ∈ Finset.range L, (1:ℚ)) +
      (∑ i ∈ Finset.range L, ((i : ℚ)-hmR L)^2) / m^2 +
      (∑ i ∈ Finset.range L, ((i : ℚ)-hmR L)^4) / D = _
    rw [centered_squares, centered_fourth]
    simp
    ring
  have eqSum : m*S = ∑ i ∈ Finset.range L, (1+(t i)^2/m^2+(t i)^4/(m^2*d i)) := by
    change m*(∑ i ∈ Finset.range L, (1:ℚ)/(m+((i:ℚ)-hmR L))) = _
    rw [paired L hL m hm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => expandTerm m (t i) hm0 (den i hi)
  change m/(1+hmV L/m^2+hmW L/(m^2*(m^2-h^2))) ≤ (L:ℚ)/S ∧
    (L:ℚ)/S ≤ m/(1+hmV L/m^2+hmW L/m^4)
  constructor
  · apply (div_le_div_iff₀ (by positivity) Spos).mpr
    rw [eqSum, ← momentSum]
    apply Finset.sum_le_sum
    intro i hi
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_left (by positivity) (mul_pos m2 bottom)
    apply mul_le_mul_of_nonneg_left _ m2.le
    dsimp [d]
    linarith [sqbound i hi]
  · apply (div_le_div_iff₀ Spos (by positivity)).mpr
    rw [eqSum, ← momentSum]
    apply Finset.sum_le_sum
    intro i hi
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_left (by positivity) (mul_pos m2 (den i hi))
    dsimp [d]
    nlinarith [mul_nonneg m2.le (sq_nonneg (t i))]

def Lq (n : ℚ) : ℚ := 3*n^2 - n + 1
def Mq (n : ℚ) : ℚ := n^3 - n^2/2 + 3*n/2 + 1
def Rq (n : ℚ) : ℚ := (Lq n - 1)/2
def Vq (n : ℚ) : ℚ := (Lq n ^ 2 - 1)/12
def Wq (n : ℚ) : ℚ := (Lq n ^ 2 - 1)*(3*Lq n ^ 2 - 7)/240
def Pq (n : ℚ) : ℚ := n^3 - n^2/2 + 3*n/4 + 1

theorem pos_m (x : ℚ) (hx : 0 ≤ x) :
    0 < Mq (x+4) := by
  have e : Mq (x+4) =
      63 + 91/2*x^1 + 23/2*x^2 + 1*x^3 := by
    simp only [Mq]
    ring
  rw [e]
  positivity

theorem pos_d (x : ℚ) (hx : 0 ≤ x) :
    0 < Mq (x+4)^2 - Rq (x+4)^2 := by
  have e : Mq (x+4)^2 - Rq (x+4)^2 =
      3485 + 5227*x^1 + 3321*x^2 + 1138*x^3 + 221*x^4 + 23*x^5 + 1*x^6 := by
    simp only [Mq, Rq, Lq]
    ring
  rw [e]
  positivity

theorem pos_r (x : ℚ) (hx : 0 ≤ x) :
    0 < Mq (x+4) - Rq (x+4) := by
  have e : Mq (x+4) - Rq (x+4) =
      41 + 34*x^1 + 10*x^2 + 1*x^3 := by
    simp only [Mq, Rq, Lq]
    ring
  rw [e]
  positivity

theorem pos_v (x : ℚ) (hx : 0 ≤ x) :
    0 ≤ Vq (x+4) := by
  have e : Vq (x+4) =
      506/3 + 345/2*x^1 + 799/12*x^2 + 23/2*x^3 + 3/4*x^4 := by
    simp only [Vq, Lq]
    ring
  rw [e]
  positivity

theorem pos_w (x : ℚ) (hx : 0 ≤ x) :
    0 ≤ Wq (x+4) := by
  have e : Wq (x+4) =
      767602/15 + 209415/2*x^1 + 281932/3*x^2 + 193315/4*x^3 + 1246141/80*x^4 + 32223/10*x^5 + 16713/40*x^6 + 621/20*x^7 + 81/80*x^8 := by
    simp only [Wq, Lq]
    ring
  rw [e]
  positivity

theorem poly_lo (x : ℚ) (hx : 0 ≤ x) :
    0 ≤ Mq (x+4)^3*(Mq (x+4)^2 - Rq (x+4)^2) - Pq (x+4)*((Mq (x+4)^2+Vq (x+4))*(Mq (x+4)^2 - Rq (x+4)^2)+Wq (x+4)) := by
  have e : Mq (x+4)^3*(Mq (x+4)^2 - Rq (x+4)^2) - Pq (x+4)*((Mq (x+4)^2+Vq (x+4))*(Mq (x+4)^2 - Rq (x+4)^2)+Wq (x+4)) =
      3157287 + 174134519/20*x^1 + 667353253/60*x^2 + 1043484979/120*x^3 + 222262945/48*x^4 + 1697611283/960*x^5 + 238296307/480*x^6 + 49548397/480*x^7 + 946741/60*x^8 + 1660679/960*x^9 + 20669/160*x^10 + 1417/240*x^11 + 1/8*x^12 := by
    simp only [Mq, Rq, Vq, Wq, Pq, Lq]
    ring
  rw [e]
  positivity

theorem poly_hi (x : ℚ) (hx : 0 ≤ x) :
    0 < (Pq (x+4)+1/4)*(Mq (x+4)^4+Vq (x+4)*Mq (x+4)^2+Wq (x+4)) - Mq (x+4)^5 := by
  have e : (Pq (x+4)+1/4)*(Mq (x+4)^4+Vq (x+4)*Mq (x+4)^2+Wq (x+4)) - Mq (x+4)^5 =
      5771887/60 + 66165623/60*x^1 + 593769493/240*x^2 + 1322343289/480*x^3 + 606081561/320*x^4 + 846303679/960*x^5 + 46454019/160*x^6 + 16536037/240*x^7 + 11298967/960*x^8 + 1360831/960*x^9 + 573/5*x^10 + 1343/240*x^11 + 1/8*x^12 := by
    simp only [Mq, Vq, Wq, Pq, Lq]
    ring
  rw [e]
  positivity

theorem div_lo (m d v w p : ℚ) (hm : 0 < m) (hd : 0 < d) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hlo : 0 ≤ m^3*d - p*((m^2+v)*d+w)) : p ≤ m/(1 + v/m^2 + w/(m^2*d)) := by
  have hD : 0 < 1 + v/m^2 + w/(m^2*d) := by positivity
  have hm' : m ≠ 0 := hm.ne'
  have hd' : d ≠ 0 := hd.ne'
  rw [le_div_iff₀ hD]
  have e : 1 + v/m^2 + w/(m^2*d) = ((m^2+v)*d+w)/(m^2*d) := by
    field_simp
  rw [e, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

theorem div_hi (m v w p : ℚ) (hm : 0 < m) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hhi : 0 < p*(m^4+v*m^2+w) - m^5) : m/(1 + v/m^2 + w/m^4) < p := by
  have hD : 0 < 1 + v/m^2 + w/m^4 := by positivity
  have hm' : m ≠ 0 := hm.ne'
  rw [div_lt_iff₀ hD]
  have e : 1 + v/m^2 + w/m^4 = (m^4+v*m^2+w)/m^4 := by
    field_simp
  rw [e, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
  linarith

theorem sum_of_list (f : ℕ → ℚ) (N : ℕ) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem a_succ (k : ℕ) : a (k + 1) =
    ⌊((3*k^2+5*k+3 : ℕ) : ℚ) /
      ∑ i ∈ Finset.range (3*k^2+5*k+3), (1 : ℚ) / ((g k + 1 + i : ℕ) : ℚ)⌋ := by
  have hL : g (k + 1) - g k = 3*k^2+5*k+3 := Nat.sub_eq_of_eq_add (by unfold g; ring)
  unfold a
  simp only [if_neg (show ¬ (k + 1 = 0) by omega), Nat.add_sub_cancel, hL, sum_of_list]

theorem H_bounds (k : ℕ) (hk : 3 ≤ k) :
    ∃ H : ℚ, a (k + 1) = ⌊H⌋ ∧ Pq ((k : ℚ) + 1) ≤ H ∧ H < Pq ((k : ℚ) + 1) + 1/4 := by
  have hx : (0 : ℚ) ≤ (k : ℚ) - 3 := sub_nonneg.mpr (by exact_mod_cast hk)
  have e4 : (k : ℚ) - 3 + 4 = (k : ℚ) + 1 := by ring
  have hpm := pos_m _ hx
  have hpd := pos_d _ hx
  have hpr := pos_r _ hx
  have hpv := pos_v _ hx
  have hpw := pos_w _ hx
  have hlo := poly_lo _ hx
  have hhi := poly_hi _ hx
  rw [e4] at hpm hpd hpr hpv hpw hlo hhi
  have hr : hmR (3*k^2+5*k+3) = Rq ((k : ℚ) + 1) := by
    unfold hmR Rq Lq
    push_cast
    ring
  have hv : hmV (3*k^2+5*k+3) = Vq ((k : ℚ) + 1) := by
    unfold hmV Vq Lq
    push_cast
    ring
  have hw : hmW (3*k^2+5*k+3) = Wq ((k : ℚ) + 1) := by
    unfold hmW Wq Lq
    push_cast
    ring
  have hL2 : 2 ≤ 3*k^2+5*k+3 := by omega
  have hmr : hmR (3*k^2+5*k+3) < Mq ((k : ℚ) + 1) := by
    rw [hr]
    linarith
  have align : ∀ i : ℕ, ((g k + 1 + i : ℕ) : ℚ) =
      Mq ((k : ℚ) + 1) + ((i : ℚ) - hmR (3*k^2+5*k+3)) := by
    intro i
    unfold g Mq hmR
    push_cast
    ring
  obtain ⟨lo, hi⟩ := hm_bounds (3*k^2+5*k+3) hL2 (Mq ((k : ℚ) + 1)) hmr
  rw [hr, hv, hw] at lo
  rw [hr, hv, hw] at hi
  refine ⟨_, a_succ k, ?_, ?_⟩
  · simp only [align]
    rw [hr]
    exact le_trans (div_lo _ _ _ _ _ hpm hpd hpv hpw hlo) lo
  · simp only [align]
    rw [hr]
    exact lt_of_le_of_lt hi (div_hi _ _ _ _ hpm hpv hpw hhi)

theorem a_1 : a 1 = 2 := by decide +kernel
theorem a_2 : a 2 = 8 := by decide +kernel
theorem a_3 : a 3 = 26 := by decide +kernel

theorem floor_big (n : ℕ) (hn : 4 ≤ n) :
    2 * a n = 2*(n : ℤ)^3 - (n : ℤ)^2 + n + 2 + 2*((n/4 : ℕ) : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨H, ha, lo, hi⟩ := H_bounds k (by omega)
  unfold Pq at lo hi
  obtain ⟨q, hq⟩ : ∃ q, k + 1 = 4*q ∨ k + 1 = 4*q+1 ∨ k + 1 = 4*q+2 ∨ k + 1 = 4*q+3 :=
    ⟨(k + 1)/4, by omega⟩
  rcases hq with hq | hq | hq | hq
  · have hkq : (k : ℚ) + 1 = 4*(q:ℚ) := by exact_mod_cast hq
    have hkz : ((k + 1 : ℕ) : ℤ) = 4*(q:ℤ) := by exact_mod_cast hq
    have hdiv : (k + 1)/4 = q := by omega
    rw [hkq] at lo hi
    have hz : a (k + 1) = (4*(q:ℤ))^3 - 2*(q:ℤ)*(4*q-1) + 1 + q := by
      rw [ha, Int.floor_eq_iff]
      constructor
      · push_cast
        linarith
      · push_cast
        linarith
    rw [hz, hdiv, hkz]
    ring
  · have hkq : (k : ℚ) + 1 = 4*(q:ℚ)+1 := by exact_mod_cast hq
    have hkz : ((k + 1 : ℕ) : ℤ) = 4*(q:ℤ)+1 := by exact_mod_cast hq
    have hdiv : (k + 1)/4 = q := by omega
    rw [hkq] at lo hi
    have hz : a (k + 1) = (4*(q:ℤ)+1)^3 - (4*(q:ℤ)+1)*(2*q) + 1 + q := by
      rw [ha, Int.floor_eq_iff]
      constructor
      · push_cast
        linarith
      · push_cast
        linarith
    rw [hz, hdiv, hkz]
    ring
  · have hkq : (k : ℚ) + 1 = 4*(q:ℚ)+2 := by exact_mod_cast hq
    have hkz : ((k + 1 : ℕ) : ℤ) = 4*(q:ℤ)+2 := by exact_mod_cast hq
    have hdiv : (k + 1)/4 = q := by omega
    rw [hkq] at lo hi
    have hz : a (k + 1) = (4*(q:ℤ)+2)^3 - (2*(q:ℤ)+1)*(4*q+1) + 1 + q := by
      rw [ha, Int.floor_eq_iff]
      constructor
      · push_cast
        linarith
      · push_cast
        linarith
    rw [hz, hdiv, hkz]
    ring
  · have hkq : (k : ℚ) + 1 = 4*(q:ℚ)+3 := by exact_mod_cast hq
    have hkz : ((k + 1 : ℕ) : ℤ) = 4*(q:ℤ)+3 := by exact_mod_cast hq
    have hdiv : (k + 1)/4 = q := by omega
    rw [hkq] at lo hi
    have hz : a (k + 1) = (4*(q:ℤ)+3)^3 - (4*(q:ℤ)+3)*(2*q+1) + 1 + q := by
      rw [ha, Int.floor_eq_iff]
      constructor
      · push_cast
        linarith
      · push_cast
        linarith
    rw [hz, hdiv, hkz]
    ring

theorem a_0 : a 0 = 0 := by decide +kernel
theorem a_4 : a 4 = 60 := by
  have h := floor_big 4 (by norm_num)
  norm_num at h
  linarith
theorem a_5 : a 5 = 117 := by
  have h := floor_big 5 (by norm_num)
  norm_num at h
  linarith
theorem a_6 : a 6 = 203 := by
  have h := floor_big 6 (by norm_num)
  norm_num at h
  linarith
theorem a_7 : a 7 = 324 := by
  have h := floor_big 7 (by norm_num)
  norm_num at h
  linarith
theorem a_8 : a 8 = 487 := by
  have h := floor_big 8 (by norm_num)
  norm_num at h
  linarith
theorem a_9 : a 9 = 696 := by
  have h := floor_big 9 (by norm_num)
  norm_num at h
  linarith
theorem a_10 : a 10 = 958 := by
  have h := floor_big 10 (by norm_num)
  norm_num at h
  linarith

theorem rec_big (m : ℕ) : a (m + 11) = 3*a (m + 10) - 3*a (m + 9) + a (m + 8) +
    a (m + 7) - 3*a (m + 6) + 3*a (m + 5) - a (m + 4) := by
  have h4 := floor_big (m + 4) (by omega)
  have c4 : ((m + 4 : ℕ) : ℤ) = (m : ℤ) + 4 := by push_cast; ring
  rw [c4] at h4
  have h5 := floor_big (m + 5) (by omega)
  have c5 : ((m + 5 : ℕ) : ℤ) = (m : ℤ) + 5 := by push_cast; ring
  rw [c5] at h5
  have h6 := floor_big (m + 6) (by omega)
  have c6 : ((m + 6 : ℕ) : ℤ) = (m : ℤ) + 6 := by push_cast; ring
  rw [c6] at h6
  have h7 := floor_big (m + 7) (by omega)
  have c7 : ((m + 7 : ℕ) : ℤ) = (m : ℤ) + 7 := by push_cast; ring
  rw [c7] at h7
  have h8 := floor_big (m + 8) (by omega)
  have c8 : ((m + 8 : ℕ) : ℤ) = (m : ℤ) + 8 := by push_cast; ring
  rw [c8] at h8
  have h9 := floor_big (m + 9) (by omega)
  have c9 : ((m + 9 : ℕ) : ℤ) = (m : ℤ) + 9 := by push_cast; ring
  rw [c9] at h9
  have h10 := floor_big (m + 10) (by omega)
  have c10 : ((m + 10 : ℕ) : ℤ) = (m : ℤ) + 10 := by push_cast; ring
  rw [c10] at h10
  have h11 := floor_big (m + 11) (by omega)
  have c11 : ((m + 11 : ℕ) : ℤ) = (m : ℤ) + 11 := by push_cast; ring
  rw [c11] at h11
  have hf : (((m + 11)/4 : ℕ) : ℤ) - 3*(((m + 10)/4 : ℕ) : ℤ) + 3*(((m + 9)/4 : ℕ) : ℤ)
      - (((m + 8)/4 : ℕ) : ℤ) - (((m + 7)/4 : ℕ) : ℤ) + 3*(((m + 6)/4 : ℕ) : ℤ)
      - 3*(((m + 5)/4 : ℕ) : ℤ) + (((m + 4)/4 : ℕ) : ℤ) = 0 := by omega
  linarith

theorem closed (n : ℕ) (hn : 0 < n) : 2*a n = (-1 : ℤ)^((n-1).factorial) +
    2*(n : ℤ)^3 - (n : ℤ)^2 + (n : ℤ) + 3 + 2*(((n-4)/4 : ℕ) : ℤ) := by
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n
    · rw [a_1]
      decide
    · rw [a_2]
      decide
    · rw [a_3]
      decide
  · have hf := floor_big n h
    have he : Even ((n-1).factorial) :=
      even_iff_two_dvd.mpr (Nat.dvd_factorial (by norm_num) (by omega))
    have hd : n/4 = (n-4)/4 + 1 := by omega
    rw [he.neg_one_pow, hf, hd]
    push_cast
    ring

theorem a_real (n : ℕ) : (a n : ℝ) = (n : ℝ)^3 - (n : ℝ)^2/2 + 3*(n : ℝ)/4 + 5/8 + (-1 : ℝ)^n/8
    + (-1 : ℝ)^(n/2)/4 + ((if n = 0 then (-1 : ℝ) else 0) + (if n = 3 then (1 : ℝ) else 0)) := by
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n
    · rw [a_0]
      norm_num
    · rw [a_1]
      norm_num
    · rw [a_2]
      norm_num
    · rw [a_3]
      norm_num
  · have hf := floor_big n h
    obtain ⟨q, hq⟩ : ∃ q, n = 4*q ∨ n = 4*q+1 ∨ n = 4*q+2 ∨ n = 4*q+3 := ⟨n/4, by omega⟩
    rcases hq with rfl | rfl | rfl | rfl
    · have d1 : (4*q)/4 = q := by omega
      have d2 : (4*q)/2 = 2*q := by omega
      have p1 : (-1 : ℝ)^(4*q) = 1 := by rw [pow_mul]; norm_num
      have p2 : (-1 : ℝ)^(2*q) = 1 := by rw [pow_mul]; norm_num
      rw [d1] at hf
      have hr := congrArg (Int.cast (R := ℝ)) hf
      push_cast at hr
      rw [d2, p1, p2, if_neg (show ¬ (4*q = 0) by omega), if_neg (show ¬ (4*q = 3) by omega)]
      push_cast
      linarith
    · have d1 : (4*q+1)/4 = q := by omega
      have d2 : (4*q+1)/2 = 2*q := by omega
      have p1 : (-1 : ℝ)^(4*q+1) = -1 := by rw [pow_add, pow_mul]; norm_num
      have p2 : (-1 : ℝ)^(2*q) = 1 := by rw [pow_mul]; norm_num
      rw [d1] at hf
      have hr := congrArg (Int.cast (R := ℝ)) hf
      push_cast at hr
      rw [d2, p1, p2, if_neg (show ¬ (4*q+1 = 0) by omega), if_neg (show ¬ (4*q+1 = 3) by omega)]
      push_cast
      linarith
    · have d1 : (4*q+2)/4 = q := by omega
      have d2 : (4*q+2)/2 = 2*q+1 := by omega
      have p1 : (-1 : ℝ)^(4*q+2) = 1 := by rw [pow_add, pow_mul]; norm_num
      have p2 : (-1 : ℝ)^(2*q+1) = -1 := by rw [pow_add, pow_mul]; norm_num
      rw [d1] at hf
      have hr := congrArg (Int.cast (R := ℝ)) hf
      push_cast at hr
      rw [d2, p1, p2, if_neg (show ¬ (4*q+2 = 0) by omega), if_neg (show ¬ (4*q+2 = 3) by omega)]
      push_cast
      linarith
    · have d1 : (4*q+3)/4 = q := by omega
      have d2 : (4*q+3)/2 = 2*q+1 := by omega
      have p1 : (-1 : ℝ)^(4*q+3) = -1 := by rw [pow_add, pow_mul]; norm_num
      have p2 : (-1 : ℝ)^(2*q+1) = -1 := by rw [pow_add, pow_mul]; norm_num
      rw [d1] at hf
      have hr := congrArg (Int.cast (R := ℝ)) hf
      push_cast at hr
      rw [d2, p1, p2, if_neg (show ¬ (4*q+3 = 0) by omega), if_neg (show ¬ (4*q+3 = 3) by omega)]
      push_cast
      linarith

noncomputable def tm (c : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℝ := c n * x^n / (n.factorial : ℝ)

theorem shift1 (c c' : ℕ → ℝ) (s x : ℝ) (h0 : c' 0 = 0)
    (h1 : ∀ n : ℕ, c' (n + 1) = ((n : ℝ) + 1) * c n) (h : HasSum (tm c x) s) :
    HasSum (tm c' x) (x * s) := by
  have key : HasSum (fun n : ℕ => tm c' x (n + 1)) (x * s - ∑ i ∈ Finset.range 1, tm c' x i) := by
    have e2 : x * s - ∑ i ∈ Finset.range 1, tm c' x i = x * s := by
      simp [tm, h0]
    have e : (fun n : ℕ => tm c' x (n + 1)) = fun n => x * tm c x n := by
      funext n
      simp only [tm]
      rw [h1, Nat.factorial_succ]
      have hf : (n.factorial : ℝ) ≠ 0 := by positivity
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    rw [e2, e]
    exact h.mul_left x
  exact (hasSum_nat_add_iff' 1).mp key

theorem sum_exp (x : ℝ) : HasSum (tm (fun _ => 1) x) (Real.exp x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp x
  rw [← Real.exp_eq_exp_ℝ] at h
  have e : tm (fun _ => 1) x = fun n : ℕ => x^n / (n.factorial : ℝ) := by
    funext n
    simp only [tm]
    ring
  rw [e]
  exact h

theorem sum_exp_neg (x : ℝ) : HasSum (tm (fun n => (-1 : ℝ)^n) x) (Real.exp (-x)) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (-x)
  rw [← Real.exp_eq_exp_ℝ] at h
  have e : tm (fun n => (-1 : ℝ)^n) x = fun n : ℕ => (-x)^n / (n.factorial : ℝ) := by
    funext n
    simp only [tm]
    rw [neg_pow x n]
  rw [e]
  exact h

theorem sum_cs (x : ℝ) : HasSum (tm (fun n => (-1 : ℝ)^(n/2)) x) (Real.cos x + Real.sin x) := by
  apply HasSum.even_add_odd
  · have h := Real.hasSum_cos x
    convert h using 1
    funext k
    simp only [tm]
    rw [show 2*k/2 = k by omega]
  · have h := Real.hasSum_sin x
    convert h using 1
    funext k
    simp only [tm]
    rw [show (2*k+1)/2 = k by omega]

theorem sum_corr (x : ℝ) :
    HasSum (tm (fun n => (if n = 0 then (-1 : ℝ) else 0) + (if n = 3 then (1 : ℝ) else 0)) x)
      (-1 + x^3/6) := by
  have t0 := hasSum_ite_eq (0 : ℕ) (-1 : ℝ)
  have t3 := hasSum_ite_eq (3 : ℕ) (x^3/6 : ℝ)
  convert t0.add t3 using 1
  funext n
  simp only [tm]
  by_cases h0 : n = 0
  · subst h0
    simp
  · by_cases h3 : n = 3
    · subst h3
      norm_num [Nat.factorial]
    · simp [h0, h3]

theorem egf (x : ℝ) : HasSum (fun n : ℕ => (a n : ℝ) * x^n / n.factorial)
      (Real.exp (-x) / 24 *
        (Real.exp x * (6*Real.sin x + 6*Real.cos x + 4*x^3 - 24) +
         Real.exp (2*x) * (24*x^3 + 60*x^2 + 30*x + 15) + 3)) := by
  have hE := sum_exp x
  have h1 := shift1 (fun _ => 1) (fun n => (n : ℝ)) _ x (by simp) (fun n => by push_cast; ring) hE
  have h2 := shift1 (fun n => (n : ℝ)) (fun n => (n : ℝ) * ((n : ℝ) - 1)) _ x (by simp)
    (fun n => by push_cast; ring) h1
  have h3 := shift1 (fun n => (n : ℝ) * ((n : ℝ) - 1))
    (fun n => (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) _ x (by simp)
    (fun n => by push_cast; ring) h2
  have total := ((((((h3.add (h2.mul_left (5/2))).add (h1.mul_left (5/4))).add
    (hE.mul_left (5/8))).add ((sum_exp_neg x).mul_left (1/8))).add
    ((sum_cs x).mul_left (1/4))).add (sum_corr x))
  have e1 : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]
    simp
  have e2 : Real.exp (-x) * Real.exp (2*x) = Real.exp x := by
    rw [← Real.exp_add]
    congr 1
    ring
  convert total using 1
  · funext n
    simp only [tm]
    rw [a_real n]
    ring
  · linear_combination ((6*Real.sin x + 6*Real.cos x + 4*x^3 - 24)/24) * e1 +
      ((24*x^3 + 60*x^2 + 30*x + 15)/24) * e2

end A227015Corrected

open OMA.S_oeis_a227015 A227015Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a227015.main := by
  refine ⟨?_, ?_, closed, egf⟩
  · intro n _ hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    have e1 : m + 11 - 1 = m + 10 := by omega
    have e2 : m + 11 - 2 = m + 9 := by omega
    have e3 : m + 11 - 3 = m + 8 := by omega
    have e4 : m + 11 - 4 = m + 7 := by omega
    have e5 : m + 11 - 5 = m + 6 := by omega
    have e6 : m + 11 - 6 = m + 5 := by omega
    have e7 : m + 11 - 7 = m + 4 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7]
    exact rec_big m
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((X-1)^4 * (1 + X + X^2 + X^3) : ℤ⟦X⟧) =
        1 - C 3 * X^1 + C 3 * X^2 - X^3 - X^4 + C 3 * X^5 - C 3 * X^6 + X^7 := by
      rw [← hC 3]
      ring
    have h2 : (X * (2 + 2*X + 8*X^2 + 4*X^3 + 5*X^4 + 4*X^5 - 2*X^6 +
        3*X^7 - 3*X^8 + X^9) : ℤ⟦X⟧) =
        C 2 * X^1 + C 2 * X^2 + C 8 * X^3 + C 4 * X^4 + C 5 * X^5 + C 4 * X^6 - C 2 * X^7 +
          C 3 * X^8 - C 3 * X^9 + X^10 := by
      rw [← hC 2, ← hC 8, ← hC 4, ← hC 5, ← hC 3]
      ring
    rw [h1, h2]
    simp only [mul_add, mul_sub, mul_one, mul_left_comm (PowerSeries.mk a) (C (3 : ℤ))]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_X_pow,
      coeff_mk]
    rcases Nat.lt_or_ge n 11 with h | h
    · interval_cases n <;>
        simp [a_0, a_1, a_2, a_3, a_4, a_5, a_6, a_7, a_8, a_9, a_10]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
      have hr := rec_big m
      have e1 : m + 11 - 1 = m + 10 := by omega
      have e2 : m + 11 - 2 = m + 9 := by omega
      have e3 : m + 11 - 3 = m + 8 := by omega
      have e4 : m + 11 - 4 = m + 7 := by omega
      have e5 : m + 11 - 5 = m + 6 := by omega
      have e6 : m + 11 - 6 = m + 5 := by omega
      have e7 : m + 11 - 7 = m + 4 := by omega
      simp only [e1, e2, e3, e4, e5, e6, e7]
      simp only [if_pos (show 1 ≤ m + 11 by omega),
        if_pos (show 2 ≤ m + 11 by omega),
        if_pos (show 3 ≤ m + 11 by omega),
        if_pos (show 4 ≤ m + 11 by omega),
        if_pos (show 5 ≤ m + 11 by omega),
        if_pos (show 6 ≤ m + 11 by omega),
        if_pos (show 7 ≤ m + 11 by omega),
        if_pos (show 8 ≤ m + 11 by omega),
        if_pos (show 9 ≤ m + 11 by omega),
        if_neg (show ¬ (m + 11 = 10) by omega),
        if_neg (show ¬ (m + 11 - 8 = 0) by omega),
        if_neg (show ¬ (m + 11 - 9 = 0) by omega),
        if_neg (show ¬ (m + 4 = 0) by omega),
        if_neg (show ¬ (m + 5 = 0) by omega),
        if_neg (show ¬ (m + 6 = 0) by omega),
        if_neg (show ¬ (m + 7 = 0) by omega),
        if_neg (show ¬ (m + 8 = 0) by omega),
        if_neg (show ¬ (m + 9 = 0) by omega),
        if_neg (show ¬ (m + 10 = 0) by omega)]
      linarith

