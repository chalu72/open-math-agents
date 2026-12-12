import OMAStatements.S_oeis_a002760

import Mathlib

/-!
# OEIS A002760: 8, 9 is the only pair of consecutive positive squares or cubes

Lebesgue's equation a^2 + 1 = b^3 in the Gaussian integers; Euler's equation a^3 + 1 = b^2 reduced to x^3 + y^3 = 2z^3,
which is settled by descent with Eisenstein integers built in the file.
-/

namespace A002760Corrected
open OMA.S_oeis_a002760


theorem p59_unit_cube (u : GaussianInt) (hu : IsUnit u) : u = (star u) ^ 3 := by
  have hn := (Zsqrtd.norm_eq_one_iff' (by norm_num) u).mpr hu
  rw [Zsqrtd.norm_def] at hn
  have h1 : u.re * u.re + u.im * u.im = 1 := by linarith
  have hr : -1 ≤ u.re ∧ u.re ≤ 1 := by constructor <;> nlinarith
  have hi : -1 ≤ u.im ∧ u.im ≤ 1 := by constructor <;> nlinarith
  obtain ⟨r, i⟩ := u
  simp only at h1 hr hi
  obtain ⟨hr1, hr2⟩ := hr
  obtain ⟨hi1, hi2⟩ := hi
  interval_cases r <;> interval_cases i <;> simp at h1 <;> rfl

theorem p59_gauss (c : ℤ) (e : GaussianInt) (h : (⟨c, 1⟩ : GaussianInt) = e ^ 3) : c = 0 := by
  have h3 : e ^ 3 = e * e * e := by ring
  rw [h3] at h
  have hre := congrArg Zsqrtd.re h
  have him := congrArg Zsqrtd.im h
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] at hre him
  obtain ⟨x, y⟩ := e
  simp only at hre him
  have hy : y * (3 * x ^ 2 - y ^ 2) = 1 := by linarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hy with h1 | h1
  · subst h1
    obtain ⟨k, hk⟩ : ∃ k, x ^ 2 = k := ⟨_, rfl⟩
    rw [hk] at hy
    omega
  · subst h1
    have hx : x ^ 2 = 0 := by nlinarith
    have : x = 0 := pow_eq_zero_iff (by norm_num) |>.mp hx
    subst this
    linarith

theorem p59_leb (a b : ℕ) (h : a ^ 2 + 1 = b ^ 3) : a = 0 := by
  obtain ⟨c, hc | hc⟩ := Nat.even_or_odd' a
  · subst hc
    have hz : (⟨2 * c, 1⟩ : GaussianInt) * ⟨2 * c, -1⟩ = ((b : ℤ) : GaussianInt) ^ 3 := by
      have : ((2 * c) ^ 2 + 1 : ℤ) = (b : ℤ) ^ 3 := by exact_mod_cast h
      rw [← Int.cast_pow, ← this]
      ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] <;> ring
    have hcop : IsCoprime (⟨2 * c, 1⟩ : GaussianInt) ⟨2 * c, -1⟩ := by
      refine ⟨⟨2 * c, -1 + 2 * c ^ 2⟩, ⟨0, -2 * c ^ 2⟩, ?_⟩
      ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
    obtain ⟨d, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hz
    have he : (⟨2 * c, 1⟩ : GaussianInt) = (d * star (u : GaussianInt)) ^ 3 := by
      rw [← hu, mul_pow, ← p59_unit_cube _ u.isUnit]
    have := p59_gauss _ _ he
    omega
  · exfalso
    subst hc
    obtain ⟨d, hd | hd⟩ := Nat.even_or_odd' b <;> subst hd <;> ring_nf at h
    · obtain ⟨k, hk⟩ : ∃ k, c ^ 2 = k := ⟨_, rfl⟩
      obtain ⟨m, hm⟩ : ∃ m, d ^ 3 = m := ⟨_, rfl⟩
      rw [hk, hm] at h
      omega
    · obtain ⟨k, hk⟩ : ∃ k, c ^ 2 = k := ⟨_, rfl⟩
      obtain ⟨m, hm⟩ : ∃ m, d ^ 3 = m := ⟨_, rfl⟩
      obtain ⟨m2, hm2⟩ : ∃ m, d ^ 2 = m := ⟨_, rfl⟩
      rw [hk, hm, hm2] at h
      omega


structure P59E where
  re : ℤ
  im : ℤ

theorem p59E_ext {x y : P59E} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

instance : Zero P59E := ⟨⟨0, 0⟩⟩
instance : One P59E := ⟨⟨1, 0⟩⟩
instance : Add P59E := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg P59E := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Mul P59E := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩

theorem p59E_zero_re : (0 : P59E).re = 0 := rfl
theorem p59E_zero_im : (0 : P59E).im = 0 := rfl
theorem p59E_one_re : (1 : P59E).re = 1 := rfl
theorem p59E_one_im : (1 : P59E).im = 0 := rfl
theorem p59E_add_re (x y : P59E) : (x + y).re = x.re + y.re := rfl
theorem p59E_add_im (x y : P59E) : (x + y).im = x.im + y.im := rfl
theorem p59E_neg_re (x : P59E) : (-x).re = -x.re := rfl
theorem p59E_neg_im (x : P59E) : (-x).im = -x.im := rfl
theorem p59E_mul_re (x y : P59E) : (x * y).re = x.re * y.re - x.im * y.im := rfl
theorem p59E_mul_im (x y : P59E) : (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl

instance p59E_acg : AddCommGroup P59E := by
  refine
  { sub := fun a b => a + -b
    nsmul := @nsmulRec P59E ⟨0⟩ ⟨(· + ·)⟩
    zsmul := @zsmulRec P59E ⟨0⟩ ⟨(· + ·)⟩ ⟨Neg.neg⟩ (@nsmulRec P59E ⟨0⟩ ⟨(· + ·)⟩)
    add_assoc := ?_
    zero_add := ?_
    add_zero := ?_
    neg_add_cancel := ?_
    add_comm := ?_ } <;>
  intros <;> apply p59E_ext <;>
  simp only [p59E_add_re, p59E_add_im, p59E_neg_re, p59E_neg_im, p59E_zero_re, p59E_zero_im] <;> ring

instance p59E_agwo : AddGroupWithOne P59E :=
  { p59E_acg with
    natCast := fun n => ⟨n, 0⟩
    intCast := fun n => ⟨n, 0⟩
    natCast_zero := rfl
    natCast_succ := fun n => p59E_ext (by simp [p59E_add_re, p59E_one_re]) (by rfl)
    intCast_ofNat := fun n => rfl
    intCast_negSucc := fun n => p59E_ext (by rfl) (by rfl) }

instance p59E_cr : CommRing P59E := by
  refine
  { p59E_agwo with
    npow := @npowRec P59E ⟨1⟩ ⟨(· * ·)⟩,
    add_comm := ?_
    left_distrib := ?_
    right_distrib := ?_
    zero_mul := ?_
    mul_zero := ?_
    mul_assoc := ?_
    one_mul := ?_
    mul_one := ?_
    mul_comm := ?_ } <;>
  intros <;> apply p59E_ext <;>
  simp only [p59E_add_re, p59E_add_im, p59E_mul_re, p59E_mul_im, p59E_zero_re, p59E_zero_im,
    p59E_one_re, p59E_one_im] <;> ring

theorem p59E_sub_re (x y : P59E) : (x - y).re = x.re - y.re := by
  rw [sub_eq_add_neg, p59E_add_re, p59E_neg_re]; ring
theorem p59E_sub_im (x y : P59E) : (x - y).im = x.im - y.im := by
  rw [sub_eq_add_neg, p59E_add_im, p59E_neg_im]; ring

def p59N (x : P59E) : ℤ := x.re * x.re - x.re * x.im + x.im * x.im

theorem p59N_mul (x y : P59E) : p59N (x * y) = p59N x * p59N y := by
  simp only [p59N, p59E_mul_re, p59E_mul_im]; ring

theorem p59N_nonneg (x : P59E) : 0 ≤ p59N x := by
  unfold p59N; nlinarith [sq_nonneg (2 * x.re - x.im), sq_nonneg x.im]

theorem p59N_pos (x : P59E) (h : x ≠ 0) : 0 < p59N x := by
  rcases (p59N_nonneg x).lt_or_eq with h1 | h1
  · exact h1
  · exfalso; apply h
    unfold p59N at h1
    have h2 : x.im = 0 := by nlinarith [sq_nonneg (2 * x.re - x.im), sq_nonneg x.im]
    have h3 : x.re = 0 := by rw [h2] at h1; nlinarith
    exact p59E_ext h3 h2

instance : Nontrivial P59E := ⟨⟨0, 1, fun h => by
  have := congrArg P59E.re h
  rw [p59E_zero_re, p59E_one_re] at this
  omega⟩⟩

def p59Q (x y : P59E) : P59E :=
  ⟨(2 * (x.re * (y.re - y.im) + x.im * y.im) + p59N y) / (2 * p59N y),
   (2 * (x.im * y.re - x.re * y.im) + p59N y) / (2 * p59N y)⟩

theorem p59_rem_lt (x y : P59E) (hy : y ≠ 0) : p59N (x - y * p59Q x y) < p59N y := by
  have hn := p59N_pos y hy
  set n := p59N y with hn_def
  set A := x.re * (y.re - y.im) + x.im * y.im
  set B := x.im * y.re - x.re * y.im
  have key : p59N (x - y * p59Q x y) * n =
      (A - n * (p59Q x y).re) * (A - n * (p59Q x y).re)
      - (A - n * (p59Q x y).re) * (B - n * (p59Q x y).im)
      + (B - n * (p59Q x y).im) * (B - n * (p59Q x y).im) := by
    simp only [hn_def, A, B, p59N, p59E_sub_re, p59E_sub_im, p59E_mul_re, p59E_mul_im]; ring
  have h1 := Int.emod_add_ediv_mul (2 * A + n) (2 * n)
  have h2 := Int.emod_nonneg (2 * A + n) (by omega : 2 * n ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * A + n) (by omega : 0 < 2 * n)
  have h4 := Int.emod_add_ediv_mul (2 * B + n) (2 * n)
  have h5 := Int.emod_nonneg (2 * B + n) (by omega : 2 * n ≠ 0)
  have h6 := Int.emod_lt_of_pos (2 * B + n) (by omega : 0 < 2 * n)
  have e1 : (p59Q x y).re = (2 * A + n) / (2 * n) := rfl
  have e2 : (p59Q x y).im = (2 * B + n) / (2 * n) := rfl
  rw [← e1] at h1
  rw [← e2] at h4
  set u := A - n * (p59Q x y).re
  set v := B - n * (p59Q x y).im
  have hu1 : -n ≤ 2 * u := by nlinarith
  have hu2 : 2 * u ≤ n := by nlinarith
  have hv1 : -n ≤ 2 * v := by nlinarith
  have hv2 : 2 * v ≤ n := by nlinarith
  have : 4 * (p59N (x - y * p59Q x y) * n) ≤ 3 * (n * n) := by
    rw [key]; nlinarith
  nlinarith

instance p59E_ed : EuclideanDomain P59E :=
  { p59E_cr, (inferInstance : Nontrivial P59E) with
    quotient := p59Q
    remainder := fun x y => x - y * p59Q x y
    quotient_zero := fun x => by
      apply p59E_ext <;> simp [p59Q, p59N, p59E_zero_re, p59E_zero_im]
    quotient_mul_add_remainder_eq := fun _ _ => by ring
    r := _
    r_wellFounded := (measure (Int.natAbs ∘ p59N)).wf
    remainder_lt := fun x y hy => by
      show (p59N _).natAbs < (p59N y).natAbs
      have := p59_rem_lt x y hy
      have := p59N_nonneg (x - y * p59Q x y)
      omega
    mul_left_not_lt := fun a b hb => by
      show ¬ (p59N (a * b)).natAbs < (p59N a).natAbs
      rw [p59N_mul]
      have := p59N_pos b hb
      have := p59N_nonneg a
      have : p59N a ≤ p59N a * p59N b := by nlinarith
      omega }



theorem p59E_cube (g : P59E) :
    g ^ 3 = ⟨g.re ^ 3 + g.im ^ 3 - 3 * g.re * g.im ^ 2, 3 * g.re ^ 2 * g.im - 3 * g.re * g.im ^ 2⟩ := by
  rw [pow_three]
  apply p59E_ext <;> simp only [p59E_mul_re, p59E_mul_im] <;> ring

theorem p59_E1 (p q c d : ℤ) (hre : p + q = c ^ 3 + d ^ 3 - 3 * c * d ^ 2)
    (him : 2 * q = 3 * c ^ 2 * d - 3 * c * d ^ 2) :
    ∃ a b : ℤ, p = a ^ 3 - 9 * a * b ^ 2 ∧ q = 3 * a ^ 2 * b - 3 * b ^ 3 := by
  obtain ⟨f, hf | hf⟩ := Int.even_or_odd' d
  · subst hf
    refine ⟨c - f, f, ?_, ?_⟩ <;> nlinarith
  · obtain ⟨e, he | he⟩ := Int.even_or_odd' c
    · subst he hf
      refine ⟨2 * f + 1 - e, -e, ?_, ?_⟩ <;> nlinarith
    · subst he hf
      refine ⟨-(2 * f + 1) - (e - f), e - f, ?_, ?_⟩ <;> nlinarith

theorem p59_par (p q c d r i j : ℤ)
    (hre : (c ^ 3 + d ^ 3 - 3 * c * d ^ 2) * r - (3 * c ^ 2 * d - 3 * c * d ^ 2) * i = p + q)
    (him : (c ^ 3 + d ^ 3 - 3 * c * d ^ 2) * i + (3 * c ^ 2 * d - 3 * c * d ^ 2) * r
      - (3 * c ^ 2 * d - 3 * c * d ^ 2) * i = 2 * q)
    (hj : p + q = 2 * j + 1) (hri : (r = 0 ∧ (i = 1 ∨ i = -1)) ∨ (r = i ∧ (i = 1 ∨ i = -1))) : False := by
  have h1 := congrArg (fun t : ℤ => (t : ZMod 2)) hre
  have h2 := congrArg (fun t : ℤ => (t : ZMod 2)) him
  have h3 := congrArg (fun t : ℤ => (t : ZMod 2)) hj
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one] at h1 h2 h3
  rcases hri with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg] at h1 h2 <;>
  generalize (c : ZMod 2) = C at h1 h2 h3 <;>
  generalize (d : ZMod 2) = D at h1 h2 h3 <;>
  generalize (p : ZMod 2) = P at h1 h2 h3 <;>
  generalize (q : ZMod 2) = Q at h1 h2 h3 <;>
  generalize (j : ZMod 2) = J at h1 h2 h3 <;>
  revert C D P Q J <;> decide

theorem p59E_unitN (u : P59E) (hu : IsUnit u) : p59N u = 1 := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
  have h := congrArg p59N hv
  rw [p59N_mul] at h
  have h1 : p59N (1 : P59E) = 1 := rfl
  rw [h1] at h
  exact Int.eq_one_of_mul_eq_one_right (p59N_nonneg u) h

theorem p59_E (p q w : ℤ) (h : p ^ 2 + 3 * q ^ 2 = w ^ 3) (hc : IsCoprime p (3 * q))
    (hpar : Odd (p + q)) :
    ∃ a b : ℤ, p = a ^ 3 - 9 * a * b ^ 2 ∧ q = 3 * a ^ 2 * b - 3 * b ^ 3 := by
  obtain ⟨j, hj⟩ := hpar
  obtain ⟨u, v, huv⟩ := hc
  have hk : p ^ 2 + 3 * q ^ 2 = 2 * (2 * j ^ 2 + 2 * j + q ^ 2 - p * q) + 1 := by
    have : p = 2 * j + 1 - q := by linarith
    subst this; ring
  set k := 2 * j ^ 2 + 2 * j + q ^ 2 - p * q
  have hab : (⟨p + q, 2 * q⟩ : P59E) * ⟨p - q, -2 * q⟩ = (⟨w, 0⟩ : P59E) ^ 3 := by
    rw [p59E_cube]
    apply p59E_ext <;> simp only [p59E_mul_re, p59E_mul_im]
    · linear_combination h
    · ring
  have hcop : IsCoprime (⟨p + q, 2 * q⟩ : P59E) ⟨p - q, -2 * q⟩ := by
    refine ⟨⟨p - q - k * u + k * v, -2 * q + 2 * k * v⟩, ⟨-k * u - k * v, -2 * k * v⟩, ?_⟩
    apply p59E_ext <;>
      simp only [p59E_add_re, p59E_add_im, p59E_mul_re, p59E_mul_im, p59E_one_re, p59E_one_im]
    · linear_combination (-2 * k) * huv + hk
    · ring
  obtain ⟨g, U, hU⟩ := exists_associated_pow_of_mul_eq_pow' hcop hab
  have hN := p59E_unitN _ U.isUnit
  rw [p59E_cube] at hU
  generalize (U : P59E) = V at hU hN
  obtain ⟨c, d⟩ := g
  obtain ⟨r, i⟩ := V
  have hre := congrArg P59E.re hU
  have him := congrArg P59E.im hU
  simp only [p59E_mul_re, p59E_mul_im] at hre him
  unfold p59N at hN
  simp only at hN
  have hi1 : -1 ≤ i ∧ i ≤ 1 := by constructor <;> nlinarith [sq_nonneg (2 * r - i)]
  have hr1 : -1 ≤ r ∧ r ≤ 1 := by constructor <;> nlinarith [sq_nonneg (2 * i - r)]
  obtain ⟨hi1, hi2⟩ := hi1
  obtain ⟨hr1, hr2⟩ := hr1
  interval_cases r <;> interval_cases i <;> norm_num at hN
  · exact (p59_par p q c d (-1) (-1) j hre him hj (Or.inr ⟨rfl, Or.inr rfl⟩)).elim
  · exact p59_E1 p q (-c) (-d) (by linear_combination -hre) (by linear_combination -him)
  · exact (p59_par p q c d 0 (-1) j hre him hj (Or.inl ⟨rfl, Or.inr rfl⟩)).elim
  · exact (p59_par p q c d 0 1 j hre him hj (Or.inl ⟨rfl, Or.inl rfl⟩)).elim
  · exact p59_E1 p q c d (by linear_combination -hre) (by linear_combination -him)
  · exact (p59_par p q c d 1 1 j hre him hj (Or.inr ⟨rfl, Or.inl rfl⟩)).elim


theorem p59_cZ (a b c : ℤ) (h : IsCoprime a b) (hab : a * b = c ^ 3) : ∃ d, a = d ^ 3 := by
  obtain ⟨d, hd⟩ := exists_associated_pow_of_mul_eq_pow' h hab
  rcases Int.associated_iff.mp hd with h1 | h1
  · exact ⟨d, h1.symm⟩
  · exact ⟨-d, by linear_combination h1⟩

theorem p59_three (A B C R : ℤ) (hAB : IsCoprime A B) (hAC : IsCoprime A C) (hBC : IsCoprime B C)
    (h : A * B * C = R ^ 3) : (∃ u, A = u ^ 3) ∧ (∃ s, B = s ^ 3) ∧ (∃ t, C = t ^ 3) :=
  ⟨p59_cZ A (B * C) R (hAB.mul_right hAC) (by rw [← h]; ring),
   p59_cZ B (A * C) R (hAB.symm.mul_right hBC) (by rw [← h]; ring),
   p59_cZ C (A * B) R (hAC.symm.mul_right hBC.symm) (by rw [← h]; ring)⟩

theorem p59_pm (e g : ℤ) (hc : IsCoprime e g) (ho : Odd (e - g)) : IsCoprime (e - g) (e + g) := by
  obtain ⟨u, v, huv⟩ := hc
  obtain ⟨m, hm⟩ := ho
  exact ⟨1 - m * (u - v), -m * (u + v), by linear_combination (-2 * m) * huv + hm⟩

theorem p59_em (e g : ℤ) (hc : IsCoprime e g) : IsCoprime e (e - g) ∧ IsCoprime e (e + g) := by
  obtain ⟨u, v, huv⟩ := hc
  exact ⟨⟨u + v, -v, by linear_combination huv⟩, ⟨u - v, v, by linear_combination huv⟩⟩

theorem p59_gm (e g : ℤ) (hc : IsCoprime e g) : IsCoprime g (e - g) ∧ IsCoprime g (e + g) := by
  obtain ⟨u, v, huv⟩ := hc
  exact ⟨⟨v + u, u, by linear_combination huv⟩, ⟨v - u, u, by linear_combination huv⟩⟩

theorem p59_lt (U z : ℤ) (h : |U| ^ 3 < |z| ^ 3) : U.natAbs < z.natAbs := by
  have := lt_of_pow_lt_pow_left₀ 3 (abs_nonneg z) h
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at this
  exact_mod_cast this

theorem p59_par2 (e f : ℤ) (h : Odd (e ^ 3 - 9 * e * f ^ 2 + (3 * e ^ 2 * f - 3 * f ^ 3))) :
    Odd (e - f) ∧ Odd (e - 3 * f) := by
  obtain ⟨a, ha⟩ := h
  rcases Int.even_or_odd' (e - f) with ⟨m, hm | hm⟩
  · exfalso
    have he : e = f + 2 * m := by linarith
    subst he
    have h1 := congrArg (fun t : ℤ => (t : ZMod 2)) ha
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      Int.cast_one] at h1
    generalize (f : ZMod 2) = F at h1
    generalize (m : ZMod 2) = M at h1
    generalize (a : ZMod 2) = A at h1
    revert F M A
    decide
  · exact ⟨⟨m, hm⟩, ⟨m - f, by linarith⟩⟩

theorem p59_z2b (a b z : ℤ) (h : (2 * a) ^ 3 + (2 * b + 1) ^ 3 = 2 * z ^ 3) : False := by
  have h1 := congrArg (fun t : ℤ => (t : ZMod 2)) h
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one] at h1
  generalize (a : ZMod 2) = A at h1
  generalize (b : ZMod 2) = B at h1
  generalize (z : ZMod 2) = Z at h1
  revert A B Z
  decide

theorem p59_thue (x y z : ℤ) (h : x ^ 3 + y ^ 3 = 2 * z ^ 3) : x = y ∨ z = 0 := by
  suffices H : ∀ n : ℕ, ∀ x y z : ℤ, z.natAbs = n → x ^ 3 + y ^ 3 = 2 * z ^ 3 → x = y ∨ z = 0 from
    H _ x y z rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y z hn h
  by_contra hne
  push Not at hne
  obtain ⟨hxy, hz⟩ := hne
  have desc : ∀ X Y Z : ℤ, Z.natAbs < n → X ^ 3 + Y ^ 3 = 2 * Z ^ 3 → X = Y ∨ Z = 0 :=
    fun X Y Z hZ hXYZ => ih _ hZ X Y Z rfl hXYZ
  by_cases hg : IsCoprime x y
  swap
  · rw [Int.isCoprime_iff_gcd_eq_one] at hg
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
    have hgx : ((x.gcd y : ℕ) : ℤ) ∣ x := by
      exact Int.gcd_dvd_left x y
    have hgy : ((x.gcd y : ℕ) : ℤ) ∣ y := by
      exact Int.gcd_dvd_right x y
    have hpd' : (p : ℤ) ∣ ((x.gcd y : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hpd
    have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    obtain ⟨x', hx'⟩ := hpd'.trans hgx
    obtain ⟨y', hy'⟩ := hpd'.trans hgy
    subst hx' hy'
    have hPz : (p : ℤ) ∣ z := by
      have h2 : (p : ℤ) ∣ 2 * z ^ 3 := ⟨(p : ℤ) ^ 2 * (x' ^ 3 + y' ^ 3), by rw [← h]; ring⟩
      rcases hP.dvd_or_dvd h2 with h3 | h3
      · have hp2 : p = 2 := by
          have : p ∣ 2 := by exact_mod_cast h3
          exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this
        subst hp2
        have h4 : 2 * z ^ 3 = 2 * (2 * (2 * (x' ^ 3 + y' ^ 3))) := by rw [← h]; push_cast; ring
        have h5 : z ^ 3 = 2 * (2 * (x' ^ 3 + y' ^ 3)) := mul_left_cancel₀ two_ne_zero h4
        have h6 : (2 : ℤ) ∣ z := Int.prime_two.dvd_of_dvd_pow ⟨_, h5⟩
        exact_mod_cast h6
      · exact hP.dvd_of_dvd_pow h3
    obtain ⟨z', hz'⟩ := hPz
    subst hz'
    have hP0 : (p : ℤ) ≠ 0 := hP.ne_zero
    have h' : x' ^ 3 + y' ^ 3 = 2 * z' ^ 3 := by
      have : (p : ℤ) ^ 3 * (x' ^ 3 + y' ^ 3) = (p : ℤ) ^ 3 * (2 * z' ^ 3) := by linear_combination h
      exact mul_left_cancel₀ (pow_ne_zero 3 hP0) this
    have hlt : z'.natAbs < n := by
      rw [← hn, Int.natAbs_mul, Int.natAbs_natCast]
      have h2 := hp.two_le
      have h3 : z'.natAbs ≠ 0 := by
        intro h0
        apply hz
        rw [Int.natAbs_eq_zero.mp h0, mul_zero]
      have : 1 ≤ z'.natAbs := Nat.one_le_iff_ne_zero.mpr h3
      nlinarith
    rcases desc x' y' z' hlt h' with h5 | h5
    · exact hxy (by rw [h5])
    · exact hz (by rw [h5, mul_zero])
  obtain ⟨a, ha | ha⟩ := Int.even_or_odd' x <;> obtain ⟨b, hb | hb⟩ := Int.even_or_odd' y
  · obtain ⟨u, v, huv⟩ := hg
    subst ha hb
    have : 2 * (u * a + v * b) = 1 := by linear_combination huv
    generalize u * a + v * b = t at this
    omega
  · subst ha hb
    exact p59_z2b a b z h
  · subst ha hb
    exact p59_z2b b a z (by rw [← h]; ring)
  subst ha hb
  set p := a + b + 1 with hp_def
  set q := a - b with hq_def
  have hpq : p * (p ^ 2 + 3 * q ^ 2) = z ^ 3 := by
    have : 2 * (p * (p ^ 2 + 3 * q ^ 2)) = 2 * z ^ 3 := by rw [← h, hp_def, hq_def]; ring
    exact mul_left_cancel₀ two_ne_zero this
  have hq0 : q ≠ 0 := by
    intro h0
    apply hxy
    rw [hq_def] at h0
    omega
  have hp0 : p ≠ 0 := by
    intro h0
    apply hz
    rw [h0, zero_mul] at hpq
    exact pow_eq_zero_iff (by norm_num) |>.mp hpq.symm
  have hcpq : IsCoprime p q := by
    obtain ⟨u, v, huv⟩ := hg
    exact ⟨u + v, u - v, by rw [hp_def, hq_def]; linear_combination huv⟩
  have hpar : Odd (p + q) := ⟨a, by rw [hp_def, hq_def]; ring⟩
  have hpr3 : Prime (3 : ℤ) := Int.prime_three
  by_cases h3 : (3 : ℤ) ∣ p
  · obtain ⟨m, hm⟩ := h3
    have h3z : (3 : ℤ) ∣ z := hpr3.dvd_of_dvd_pow ⟨m * (p ^ 2 + 3 * q ^ 2), by rw [← hpq, hm]; ring⟩
    obtain ⟨w, hw⟩ := h3z
    have hq3 : ¬ (3 : ℤ) ∣ q := fun hd => by
      obtain ⟨u, v, huv⟩ := hcpq
      have : (3 : ℤ) ∣ u * p + v * q :=
        dvd_add (dvd_mul_of_dvd_right ⟨m, hm⟩ u) (dvd_mul_of_dvd_right hd v)
      rw [huv] at this
      norm_num at this
    have hm' : m * (3 * m ^ 2 + q ^ 2) = 3 * w ^ 3 := by
      have h1 := hpq
      rw [hm, hw] at h1
      have : (9 : ℤ) * (m * (3 * m ^ 2 + q ^ 2)) = 9 * (3 * w ^ 3) := by linear_combination h1
      exact mul_left_cancel₀ (by norm_num) this
    have h3m : (3 : ℤ) ∣ m := by
      rcases hpr3.dvd_or_dvd ⟨w ^ 3, hm'⟩ with h1 | h1
      · exact h1
      · exfalso
        have h2 : (3 : ℤ) ∣ q ^ 2 := (dvd_add_right (dvd_mul_right 3 (m ^ 2))).mp h1
        exact hq3 (hpr3.dvd_of_dvd_pow h2)
    obtain ⟨k, hk⟩ := h3m
    have hp9 : p = 9 * k := by rw [hm, hk]; ring
    have hk' : k * (q ^ 2 + 27 * k ^ 2) = w ^ 3 := by
      rw [hk] at hm'
      have : (3 : ℤ) * (k * (q ^ 2 + 27 * k ^ 2)) = 3 * w ^ 3 := by linear_combination hm'
      exact mul_left_cancel₀ (by norm_num) this
    have hk0 : k ≠ 0 := by
      intro h0
      apply hp0
      rw [hp9, h0, mul_zero]
    have hckq : IsCoprime k q := by
      have : IsCoprime (9 * k) q := by rw [← hp9]; exact hcpq
      exact this.of_mul_left_right
    have hcW : IsCoprime k (q ^ 2 + 27 * k ^ 2) := by
      obtain ⟨u, v, huv⟩ := hckq.pow_right (n := 2)
      exact ⟨u - 27 * k * v, v, by linear_combination huv⟩
    obtain ⟨R, hR⟩ := p59_cZ k _ w hcW hk'
    obtain ⟨W, hW⟩ := p59_cZ _ k w hcW.symm (by rw [mul_comm]; exact hk')
    have h3q : IsCoprime q 3 := (hpr3.coprime_iff_not_dvd.mpr hq3).symm
    have hc9 : IsCoprime q (3 * (3 * k)) := h3q.mul_right (h3q.mul_right hckq.symm)
    have hodd' : Odd (q + 3 * k) := by
      obtain ⟨a', ha'⟩ := hpar
      exact ⟨a' - 3 * k, by rw [hp9] at ha'; linarith⟩
    obtain ⟨e, f, hqe, hkf⟩ := p59_E q (3 * k) W (by rw [← hW]; ring) hc9 hodd'
    have hk2 : k = f * (e - f) * (e + f) := by
      have : (3 : ℤ) * k = 3 * (f * (e - f) * (e + f)) := by rw [hkf]; ring
      exact mul_left_cancel₀ (by norm_num) this
    have hef : IsCoprime e (3 * f) := by
      have : IsCoprime (e * (e ^ 2 - 9 * f ^ 2)) ((3 * f) * (3 * (e ^ 2 - f ^ 2))) := by
        have e1 : e * (e ^ 2 - 9 * f ^ 2) = q := by rw [hqe]; ring
        have e2 : (3 * f) * (3 * (e ^ 2 - f ^ 2)) = 3 * (3 * k) := by rw [hkf]; ring
        rw [e1, e2]
        exact hc9
      exact this.of_mul_left_left.of_mul_right_left
    have hcf : IsCoprime e f := hef.of_mul_right_right
    have hodd2 : Odd (e - f) := (p59_par2 e f (by rw [hqe, hkf] at hodd'; exact hodd')).1
    obtain ⟨hg1, hg2⟩ := p59_gm e f hcf
    have htrip : f * (e - f) * (e + f) = R ^ 3 := by rw [← hk2]; exact hR
    obtain ⟨⟨U, hU⟩, ⟨S, hS⟩, ⟨T, hT⟩⟩ :=
      p59_three _ _ _ R hg1 hg2 (p59_pm e f hcf hodd2) htrip
    have hnew : T ^ 3 + (-S) ^ 3 = 2 * U ^ 3 := by
      have h1 : T ^ 3 + (-S) ^ 3 = T ^ 3 - S ^ 3 := by ring
      rw [h1, ← hS, ← hT, ← hU]; ring
    have hk3 : k = f * (e ^ 2 - f ^ 2) := by rw [hk2]; ring
    have hne : e ^ 2 - f ^ 2 ≠ 0 := by
      intro h0
      apply hk0
      rw [hk3, h0, mul_zero]
    have hf1 : |f| ≤ |k| := by
      rw [hk3, abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg f) (Int.one_le_abs hne)
    have hq1 : 1 ≤ q ^ 2 + 27 * k ^ 2 := by
      have h1 : 1 ≤ |q| ^ 2 := one_le_pow₀ (Int.one_le_abs hq0)
      rw [sq_abs] at h1
      have h2 := sq_nonneg k
      linarith
    have hw3 : |w| ^ 3 = |k| * (q ^ 2 + 27 * k ^ 2) := by
      rw [pow_abs, ← hk', abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ q ^ 2 + 27 * k ^ 2 by positivity)]
    have hz3 : |z| ^ 3 = 27 * |w| ^ 3 := by
      rw [hw, abs_mul, mul_pow]; norm_num
    have hw0 : 0 < |w| := abs_pos.mpr (fun h0 => hz (by rw [hw, h0, mul_zero]))
    have hU3 : |U| ^ 3 = |f| := by rw [pow_abs, ← hU]
    have hw3p : 0 < |w| ^ 3 := pow_pos hw0 3
    have hlt3 : |U| ^ 3 < |z| ^ 3 := by
      rw [hU3, hz3]
      have h1 : |k| * 1 ≤ |k| * (q ^ 2 + 27 * k ^ 2) := mul_le_mul_of_nonneg_left hq1 (abs_nonneg k)
      linarith
    have hlt : U.natAbs < n := hn ▸ p59_lt U z hlt3
    rcases desc T (-S) U hlt hnew with h5 | h5
    · apply hq0
      have he0 : e = 0 := by
        have : e + f = -(e - f) := by rw [hT, hS, h5]; ring
        linarith
      rw [hqe, he0]; ring
    · apply hk0
      rw [hk3, hU, h5]; ring
  · have hc3 : IsCoprime p (3 * q) := (hpr3.coprime_iff_not_dvd.mpr h3).symm.mul_right hcpq
    have hcw : IsCoprime p (p ^ 2 + 3 * q ^ 2) := by
      obtain ⟨u, v, huv⟩ := hc3.mul_right hcpq
      exact ⟨u - v * p, v, by linear_combination huv⟩
    obtain ⟨r, hr⟩ := p59_cZ p _ z hcw hpq
    obtain ⟨w, hw⟩ := p59_cZ _ p z hcw.symm (by rw [mul_comm]; exact hpq)
    obtain ⟨e, f, hpe, hqf⟩ := p59_E p q w hw hc3 hpar
    have hf0 : f ≠ 0 := by
      intro h0
      apply hq0
      rw [hqf, h0]; ring
    have he3 : IsCoprime e (3 * f) := by
      have : IsCoprime (e * (e ^ 2 - 9 * f ^ 2)) ((3 * f) * (3 * e ^ 2 - 3 * f ^ 2)) := by
        have e1 : e * (e ^ 2 - 9 * f ^ 2) = p := by rw [hpe]; ring
        have e2 : (3 * f) * (3 * e ^ 2 - 3 * f ^ 2) = 3 * q := by rw [hqf]; ring
        rw [e1, e2]
        exact hc3
      exact this.of_mul_left_left.of_mul_right_left
    have hodd : Odd (e - 3 * f) := (p59_par2 e f (by rw [hpe, hqf] at hpar; exact hpar)).2
    obtain ⟨hm1, hm2⟩ := p59_em e (3 * f) he3
    have htrip : e * (e - 3 * f) * (e + 3 * f) = r ^ 3 := by rw [← hr, hpe]; ring
    obtain ⟨⟨U, hU⟩, ⟨S, hS⟩, ⟨T, hT⟩⟩ :=
      p59_three _ _ _ r hm1 hm2 (p59_pm e (3 * f) he3 hodd) htrip
    have hnew : S ^ 3 + T ^ 3 = 2 * U ^ 3 := by rw [← hS, ← hT, ← hU]; ring
    have hpe' : p = e * (e ^ 2 - 9 * f ^ 2) := by rw [hpe]; ring
    have hne : e ^ 2 - 9 * f ^ 2 ≠ 0 := by
      intro h0
      apply hp0
      rw [hpe', h0, mul_zero]
    have hab1 : |e| ≤ |p| := by
      rw [hpe', abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg e) (Int.one_le_abs hne)
    have hW : p ^ 2 + 3 * q ^ 2 = (e ^ 2 + 3 * f ^ 2) ^ 3 := by rw [hpe, hqf]; ring
    have h27 : 27 ≤ p ^ 2 + 3 * q ^ 2 := by
      rw [hW]
      have h1 : 1 ≤ |f| ^ 2 := one_le_pow₀ (Int.one_le_abs hf0)
      rw [sq_abs] at h1
      have h0 := sq_nonneg e
      have h2 : 3 ≤ e ^ 2 + 3 * f ^ 2 := by linarith
      calc (27 : ℤ) = 3 ^ 3 := by norm_num
        _ ≤ (e ^ 2 + 3 * f ^ 2) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
    have hU3 : |U| ^ 3 = |e| := by rw [pow_abs, ← hU]
    have hZ3 : |z| ^ 3 = |p| * (p ^ 2 + 3 * q ^ 2) := by
      rw [pow_abs, ← hpq, abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ p ^ 2 + 3 * q ^ 2 by positivity)]
    have hp1 : 1 ≤ |p| := Int.one_le_abs hp0
    have hlt3 : |U| ^ 3 < |z| ^ 3 := by
      rw [hU3, hZ3]
      have h1 := mul_le_mul_of_nonneg_left h27 (abs_nonneg p)
      linarith
    have hlt : U.natAbs < n := hn ▸ p59_lt U z hlt3
    rcases desc S T U hlt hnew with h5 | h5
    · apply hf0
      have : e - 3 * f = e + 3 * f := by rw [hS, hT, h5]
      linarith
    · apply hp0
      rw [hpe', hU, h5]; ring

theorem p59_ss (a b : ℕ) (ha : 1 ≤ a) (h : a ^ 2 + 1 = b ^ 2) : False := by
  have hab : a + 1 ≤ b := by
    by_contra hc
    have := Nat.pow_le_pow_left (show b ≤ a by omega) 2
    omega
  have := Nat.pow_le_pow_left hab 2
  nlinarith

theorem p59_cc (a b : ℕ) (ha : 1 ≤ a) (h : a ^ 3 + 1 = b ^ 3) : False := by
  have hab : a + 1 ≤ b := by
    by_contra hc
    have := Nat.pow_le_pow_left (show b ≤ a by omega) 3
    omega
  have := Nat.pow_le_pow_left hab 3
  nlinarith

theorem p59_two (s t : ℕ) (h : s ^ 3 + 2 = t ^ 3) : False := by
  have hab : s + 1 ≤ t := by
    by_contra hc
    have := Nat.pow_le_pow_left (show t ≤ s by omega) 3
    omega
  have := Nat.pow_le_pow_left hab 3
  have hs : s = 0 := by nlinarith
  subst hs
  have ht : t < 2 := by
    by_contra hc
    have := Nat.pow_le_pow_left (show 2 ≤ t by omega) 3
    omega
  interval_cases t
  all_goals omega

theorem p59_cube (x y m : ℕ) (hc : Nat.Coprime x y) (h : x * y = m ^ 3) : ∃ s, x = s ^ 3 :=
  exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc) h

theorem p59_cs (a b : ℕ) (ha : 1 ≤ a) (h : a ^ 3 + 1 = b ^ 2) : a = 2 := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      omega
    · omega⟩
  have hc : c * (c + 2) = a ^ 3 := by linarith [h]
  obtain ⟨r, hr | hr⟩ := Nat.even_or_odd' c
  · subst hr
    obtain ⟨d, hd | hd⟩ := Nat.even_or_odd' a
    · subst hd
      have hk : r * (r + 1) = 2 * d ^ 3 := by nlinarith [hc]
      obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' r
      · subst hj
        have h1 : j * (2 * j + 1) = d ^ 3 := by nlinarith [hk]
        have hcop : Nat.Coprime j (2 * j + 1) := by
          rw [← Nat.isCoprime_iff_coprime]
          exact ⟨-2, 1, by push_cast; ring⟩
        obtain ⟨t, ht⟩ := p59_cube _ _ _ hcop h1
        obtain ⟨s, hs⟩ := p59_cube _ _ _ hcop.symm (by rw [mul_comm]; exact h1)
        have hz : ((s : ℤ)) ^ 3 + (-1) ^ 3 = 2 * (t : ℤ) ^ 3 := by
          have : (2 * j + 1 : ℤ) = (s : ℤ) ^ 3 := by exact_mod_cast hs
          have : (j : ℤ) = (t : ℤ) ^ 3 := by exact_mod_cast ht
          linarith
        rcases p59_thue _ _ _ hz with h2 | h2
        · omega
        · have : t = 0 := by exact_mod_cast h2
          subst this
          simp at ht
          subst ht
          have : (2 * d) ^ 3 = 0 := by linarith
          simp at this
          omega
      · subst hj
        have h1 : (2 * j + 1) * (j + 1) = d ^ 3 := by nlinarith [hk]
        have hcop : Nat.Coprime (2 * j + 1) (j + 1) := by
          rw [← Nat.isCoprime_iff_coprime]
          exact ⟨-1, 2, by push_cast; ring⟩
        obtain ⟨s, hs⟩ := p59_cube _ _ _ hcop h1
        obtain ⟨t, ht⟩ := p59_cube _ _ _ hcop.symm (by rw [mul_comm]; exact h1)
        have hz : ((s : ℤ)) ^ 3 + 1 ^ 3 = 2 * (t : ℤ) ^ 3 := by
          have : (2 * j + 1 : ℤ) = (s : ℤ) ^ 3 := by exact_mod_cast hs
          have : (j + 1 : ℤ) = (t : ℤ) ^ 3 := by exact_mod_cast ht
          linarith
        rcases p59_thue _ _ _ hz with h2 | h2
        · have : s = 1 := by exact_mod_cast h2
          subst this
          have hj0 : j = 0 := by omega
          subst hj0
          have h8 : (2 * d) ^ 3 = 2 ^ 3 := by linarith
          have := Nat.pow_left_injective (by norm_num : 3 ≠ 0) h8
          omega
        · have : t = 0 := by exact_mod_cast h2
          subst this
          simp at ht
    · exfalso
      subst hd
      ring_nf at hc
      obtain ⟨k, hk⟩ : ∃ k, r ^ 2 = k := ⟨_, rfl⟩
      obtain ⟨m, hm⟩ : ∃ m, d ^ 3 = m := ⟨_, rfl⟩
      obtain ⟨m2, hm2⟩ : ∃ m, d ^ 2 = m := ⟨_, rfl⟩
      rw [hk, hm, hm2] at hc
      omega
  · exfalso
    subst hr
    have h1 : (2 * r + 1) * (2 * r + 3) = a ^ 3 := by linarith [hc]
    have hcop : Nat.Coprime (2 * r + 1) (2 * r + 3) := by
      rw [← Nat.isCoprime_iff_coprime]
      exact ⟨-(r + 2), r + 1, by push_cast; ring⟩
    obtain ⟨s, hs⟩ := p59_cube _ _ _ hcop h1
    obtain ⟨t, ht⟩ := p59_cube _ _ _ hcop.symm (by rw [mul_comm]; exact h1)
    exact p59_two s t (by omega)

end A002760Corrected

open OMA.S_oeis_a002760 A002760Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a002760.main := by
  intro n hn
  constructor
  · rintro ⟨⟨a, rfl⟩ | ⟨a, rfl⟩, ⟨b, hb⟩ | ⟨b, hb⟩⟩
    · have ha : 1 ≤ a := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      exact (p59_ss a b ha hb).elim
    · have := p59_leb a b hb
      subst this
      simp at hn
    · have ha : 1 ≤ a := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      have := p59_cs a b ha hb
      subst this
      norm_num
    · have ha : 1 ≤ a := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      exact (p59_cc a b ha hb).elim
  · rintro rfl
    exact ⟨Or.inr ⟨2, by norm_num⟩, Or.inl ⟨3, by norm_num⟩⟩

