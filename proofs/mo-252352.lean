import OMAStatements.S_mo_252352

import Mathlib

/-!
# MathOverflow 252352: an even real polynomial of degree 2n with all roots real is ± q(x) q(-x)

Induction on n: a root r gives the root s = |r| ≥ 0 and, by evenness, the root -s; split off (X - s)(X + s), apply the
induction hypothesis to the even quotient and take q = (X - s) q'.
-/

namespace MO252352Corrected
open OMA.S_mo_252352 Polynomial

theorem mo252_base (p : ℝ[X]) (h : p.natDegree = 0) :
    ∃ q : ℝ[X], q.natDegree = 0 ∧ (∀ x ∈ q.roots, 0 ≤ x) ∧
      (p = q * q.comp (-X) ∨ p = -(q * q.comp (-X))) := by
  rw [eq_C_of_natDegree_eq_zero h]
  set c := p.coeff 0
  refine ⟨C (Real.sqrt |c|), natDegree_C _, by simp, ?_⟩
  rw [C_comp, ← C_mul, Real.mul_self_sqrt (abs_nonneg c)]
  rcases le_total 0 c with hc | hc
  · left; rw [abs_of_nonneg hc]
  · right; rw [abs_of_nonpos hc, C_neg, neg_neg]

theorem mo252_eval_neg (p : ℝ[X]) (he : p.comp (-X) = p) (x : ℝ) :
    p.eval (-x) = p.eval x := by
  conv_rhs => rw [← he]
  simp [eval_comp]

theorem mo252_root (p : ℝ[X]) (hp0 : p ≠ 0) (he : p.comp (-X) = p) (hc : 0 < p.roots.card) :
    ∃ s : ℝ, 0 ≤ s ∧ p.IsRoot s := by
  obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp hc
  have hr' : p.IsRoot r := (mem_roots hp0).mp hr
  rcases le_total 0 r with h | h
  · exact ⟨r, h, hr'⟩
  · refine ⟨-r, by linarith, ?_⟩
    rw [IsRoot, mo252_eval_neg p he]
    exact hr'

theorem mo252_second (s : ℝ) (t : ℝ[X]) (heq : (X - C s) * t = (-X - C s) * t.comp (-X)) :
    t.IsRoot (-s) := by
  by_cases hs : s = 0
  · subst hs
    simp only [map_zero, sub_zero] at heq
    have h1 : X * (t + t.comp (-X)) = 0 := by linear_combination heq
    have h2 := (mul_eq_zero.mp h1).resolve_left X_ne_zero
    have h3 := congrArg (eval 0) h2
    simp only [eval_add, eval_comp, eval_neg, eval_X, neg_zero, eval_zero] at h3
    show eval (-0) t = 0
    rw [neg_zero]
    linarith
  · have h3 := congrArg (eval (-s)) heq
    simp only [eval_mul, eval_sub, eval_X, eval_C, eval_neg, eval_comp, neg_neg, sub_self,
      zero_mul] at h3
    have h4 : (-(2 * s)) * eval (-s) t = 0 := by linear_combination h3
    exact (mul_eq_zero.mp h4).resolve_left (by intro h; apply hs; linarith)

theorem mo252_aux (n : ℕ) : ∀ p : ℝ[X], p.natDegree = 2 * n → p.comp (-X) = p →
    p.roots.card = p.natDegree →
      ∃ q : ℝ[X], q.natDegree = n ∧ (∀ x ∈ q.roots, 0 ≤ x) ∧
        (p = q * q.comp (-X) ∨ p = -(q * q.comp (-X))) := by
  induction n with
  | zero => intro p h _ _; exact mo252_base p (by simpa using h)
  | succ n ih =>
    intro p hd he hr
    have hp0 : p ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hd; omega
    obtain ⟨s, hs0, hsr⟩ := mo252_root p hp0 he (by rw [hr, hd]; omega)
    obtain ⟨t, ht⟩ := dvd_iff_isRoot.mpr hsr
    have heq : (X - C s) * t = (-X - C s) * t.comp (-X) := by
      have := he
      rw [ht, mul_comp, sub_comp, X_comp, C_comp] at this
      exact this.symm
    obtain ⟨u, hu⟩ := dvd_iff_isRoot.mpr (mo252_second s t heq)
    subst hu
    have hu0 : u ≠ 0 := by
      intro h; apply hp0; rw [ht, h]; simp
    have hA : X - C s ≠ 0 := X_sub_C_ne_zero s
    have hB : X - C (-s) ≠ 0 := X_sub_C_ne_zero (-s)
    have hBu : (X - C (-s)) * u ≠ 0 := mul_ne_zero hB hu0
    have hdeg : p.natDegree = 1 + (1 + u.natDegree) := by
      rw [ht, natDegree_mul hA hBu, natDegree_mul hB hu0, natDegree_X_sub_C, natDegree_X_sub_C]
    have hroots : p.roots.card = 1 + (1 + u.roots.card) := by
      rw [ht, roots_mul (mul_ne_zero hA hBu), roots_mul hBu, roots_X_sub_C, roots_X_sub_C]
      simp only [Multiset.card_add, Multiset.card_singleton]
    have hud : u.natDegree = 2 * n := by omega
    have hur : u.roots.card = u.natDegree := by omega
    have hue : u.comp (-X) = u := by
      have h1 := he
      rw [ht] at h1
      simp only [mul_comp, sub_comp, neg_comp, X_comp, C_comp, map_neg] at h1
      have h2 : ((X - C s) * (X + C s)) * (u.comp (-X) - u) = 0 := by linear_combination h1
      have h3 : (X - C s) * (X + C s) ≠ 0 := by
        refine mul_ne_zero hA ?_
        have := hB; simpa [map_neg, sub_neg_eq_add] using this
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h3)
    obtain ⟨q', hq'd, hq'r, hq'⟩ := ih u hud hue hur
    have hq'0 : q' ≠ 0 := by
      intro h; apply hu0; rcases hq' with h' | h' <;> rw [h', h] <;> simp
    refine ⟨(X - C s) * q', ?_, ?_, ?_⟩
    · rw [natDegree_mul hA hq'0, natDegree_X_sub_C, hq'd]; omega
    · intro x hx
      rw [roots_mul (mul_ne_zero hA hq'0), roots_X_sub_C, Multiset.mem_add,
        Multiset.mem_singleton] at hx
      rcases hx with hx | hx
      · rw [hx]; exact hs0
      · exact hq'r x hx
    · rw [ht]
      simp only [mul_comp, sub_comp, X_comp, C_comp, map_neg]
      rcases hq' with h | h
      · right; rw [h]; ring
      · left; rw [h]; ring

end MO252352Corrected

open OMA.S_mo_252352 MO252352Corrected Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_252352.main := by
  intro n p _ hd he hr
  exact mo252_aux n p hd he hr
