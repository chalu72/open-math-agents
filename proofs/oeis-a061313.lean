import OMAStatements.S_oeis_a061313

import Mathlib

/-!
# OEIS A061313: a(n) + 2 is the Hirzebruch sum of the n-th Stern–Brocot fraction, for n ≥ 2

* `steps n = f n`, where `f 1 = 0`, `f (2m) = f m + 1`, `f (2m + 1) = f (m + 1) + 2` (the recurrence
  of the entry): `f` is attained by a path, and `f n ≤ f (n + 1) + 1` shows no path is shorter.
* `key`: for neighbouring fractions `u < v` (determinant 1) with mediant `x = u + v`, the right child
  `u + 2v` of `x` has Hirzebruch sum one larger than `x` and the left child `2u + v` has sum two
  larger. Induction on the denominator of `x`: one step of the expansion maps `u`, `v` to another
  pair of neighbours with a smaller mediant; the base case is `v` an integer.
* Index `2n` is the right child and index `2n - 1` the left child of index `n` (heap nodes `2j + 1`
  and `2j` of the node `j = n - 1`), which matches `f (2n) = f n + 1` and `f (2n - 1) = f n + 2`;
  both sides are 3 at n = 2.
-/

namespace A061313Corrected
open OMA.S_oeis_a061313


/-! ### The number of steps -/

/-- The recurrence of the entry: `f 1 = 0`, `f (2m) = f m + 1`, `f (2m + 1) = f (m + 1) + 2`. -/
def f (n : ℕ) : ℕ :=
  if n < 2 then 0 else if n % 2 = 0 then f (n / 2) + 1 else f ((n + 1) / 2) + 2
termination_by n
decreasing_by all_goals omega

lemma f_one : f 1 = 0 := by
  rw [f]
  simp

lemma f_even (m : ℕ) (hm : 1 ≤ m) : f (2 * m) = f m + 1 := by
  rw [f]
  have h1 : ¬ 2 * m < 2 := by omega
  have h2 : 2 * m % 2 = 0 := by omega
  have h3 : 2 * m / 2 = m := by omega
  rw [if_neg h1, if_pos h2, h3]

lemma f_odd (m : ℕ) (hm : 1 ≤ m) : f (2 * m + 1) = f (m + 1) + 2 := by
  rw [f]
  have h1 : ¬ 2 * m + 1 < 2 := by omega
  have h2 : ¬ (2 * m + 1) % 2 = 0 := by omega
  have h3 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  rw [if_neg h1, if_neg h2, h3]

lemma f_lip : ∀ n : ℕ, 1 ≤ n → f n ≤ f (n + 1) + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm : 1 ≤ m := by omega
      rw [f_even m hm, f_odd m hm]
      have := ih m (by omega) hm
      omega
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · have h1 : f (2 * 0 + 1) = 0 := f_one
        omega
      · have e : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
        rw [f_odd m hm, e, f_even (m + 1) (by omega)]

lemma pc_pos {n k : ℕ} (h : PathCost n k) : 1 ≤ n := by
  induction h with
  | start => exact le_rfl
  | double _ ih => omega
  | subtract _ _ => omega

lemma pc_lower {n k : ℕ} (h : PathCost n k) : f n ≤ k := by
  induction h with
  | start => exact le_of_eq f_one
  | double h ih =>
    rw [f_even _ (pc_pos h)]
    omega
  | @subtract n k h ih =>
    have h2 : f (n + 1) ≤ f (n + 2) + 1 := f_lip (n + 1) (by omega)
    omega

lemma pc_upper : ∀ n : ℕ, 1 ≤ n → PathCost n (f n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm : 1 ≤ m := by omega
      rw [f_even m hm]
      exact PathCost.double (ih m (by omega) hm)
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · show PathCost 1 (f 1)
        rw [f_one]
        exact PathCost.start
      · rw [f_odd m hm]
        have h := PathCost.double (ih (m + 1) (by omega) (by omega))
        have e : 2 * (m + 1) = 2 * m + 2 := by ring
        rw [e] at h
        exact PathCost.subtract h

lemma steps_eq (n : ℕ) (hn : 1 ≤ n) : steps n = f n := by
  unfold steps
  apply le_antisymm
  · exact Nat.sInf_le (pc_upper n hn)
  · exact le_csInf ⟨f n, pc_upper n hn⟩ (fun k hk => pc_lower hk)

/-! ### The Hirzebruch sum -/

lemma hirz_int (m : ℕ) : hirzSum m 1 = m := by
  rw [hirzSum, dif_neg one_ne_zero, if_pos (Nat.mod_one m), Nat.div_one]

/-- One step of the expansion for a fraction strictly between `k` and `k + 1`. -/
lemma hirz_step (Q k t : ℕ) (ht : 0 < t) (htQ : t < Q) :
    hirzSum (k * Q + t) Q = k + 1 + hirzSum Q (Q - t) := by
  have hQ : Q ≠ 0 := by omega
  have ht0 : ¬ t = 0 := by omega
  have hmod : (k * Q + t) % Q = t := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htQ]
  have hdiv : (k * Q + t) / Q = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt htQ, Nat.zero_add]
  conv_lhs => rw [hirzSum]
  rw [dif_neg hQ, hmod, if_neg ht0, hdiv]

lemma hirz_two (m : ℕ) : hirzSum (2 * m + 1) 2 = m + 3 := by
  have h := hirz_step 2 m 1 (by norm_num) (by norm_num)
  have e : m * 2 + 1 = 2 * m + 1 := by ring
  rw [e] at h
  have h2 : hirzSum 2 (2 - 1) = 2 := hirz_int 2
  omega

/-- For two neighbouring fractions `u = p1/q1 < v = p2/q2` (determinant 1), with mediant `x`:
the fraction `u + 2v` (the right child of `x`) has Hirzebruch sum one larger than `x`, and the
fraction `2u + v` (the left child of `x`) has Hirzebruch sum two larger. -/
lemma key : ∀ N p1 q1 p2 q2 : ℕ, q1 + q2 = N → 1 ≤ q1 → 1 ≤ q2 → p2 * q1 = p1 * q2 + 1 →
    hirzSum (p1 + 2 * p2) (q1 + 2 * q2) = hirzSum (p1 + p2) (q1 + q2) + 1 ∧
    hirzSum (2 * p1 + p2) (2 * q1 + q2) = hirzSum (p1 + p2) (q1 + q2) + 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro p1 q1 p2 q2 hN hq1 hq2 hdet
    obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < q1 ∧ p1 = k * q1 + r :=
      ⟨p1 / q1, p1 % q1, Nat.mod_lt _ (by omega), by
        rw [mul_comm]; exact (Nat.div_add_mod p1 q1).symm⟩
    have hlo : k * q2 < p2 := by
      by_contra hc
      rw [not_lt] at hc
      have h3 : p2 * q1 ≤ k * q2 * q1 := Nat.mul_le_mul_right q1 hc
      have h4 : k * q2 * q1 = k * q1 * q2 := by ring
      have h5 : (k * q1 + r) * q2 = k * q1 * q2 + r * q2 := by ring
      omega
    obtain ⟨s, rfl⟩ : ∃ s, p2 = k * q2 + s := ⟨p2 - k * q2, by omega⟩
    have hs1 : 1 ≤ s := by omega
    have hdet' : s * q1 = r * q2 + 1 := by
      have h5 : (k * q2 + s) * q1 = k * q1 * q2 + s * q1 := by ring
      have h6 : (k * q1 + r) * q2 = k * q1 * q2 + r * q2 := by ring
      omega
    obtain ⟨α, rfl⟩ : ∃ α, q1 = r + α := ⟨q1 - r, by omega⟩
    have hα : 1 ≤ α := by omega
    have hs2 : s ≤ q2 := by
      by_contra hc
      rw [not_le] at hc
      have h7 : (q2 + 1) * (r + α) ≤ s * (r + α) := Nat.mul_le_mul_right _ hc
      have h8 : (q2 + 1) * (r + α) = r * q2 + α * q2 + r + α := by ring
      have h9 : 1 ≤ α * q2 := Nat.mul_pos hα hq2
      omega
    obtain ⟨β, rfl⟩ : ∃ β, q2 = s + β := ⟨q2 - s, by omega⟩
    have hdet'' : s * α = r * β + 1 := by
      have h5 : s * (r + α) = s * r + s * α := by ring
      have h6 : r * (s + β) = s * r + r * β := by ring
      omega
    have e1 : (k * (r + α) + r) + (k * (s + β) + s) =
        k * ((r + α) + (s + β)) + (r + s) := by ring
    have e2 : (k * (r + α) + r) + 2 * (k * (s + β) + s) =
        k * ((r + α) + 2 * (s + β)) + (r + 2 * s) := by ring
    have e3 : 2 * (k * (r + α) + r) + (k * (s + β) + s) =
        k * (2 * (r + α) + (s + β)) + (2 * r + s) := by ring
    rw [e1, e2, e3, hirz_step ((r + α) + (s + β)) k (r + s) (by omega) (by omega),
      hirz_step ((r + α) + 2 * (s + β)) k (r + 2 * s) (by omega) (by omega),
      hirz_step (2 * (r + α) + (s + β)) k (2 * r + s) (by omega) (by omega)]
    have a1 : (r + α) + (s + β) - (r + s) = α + β := by omega
    have a2 : (r + α) + 2 * (s + β) - (r + 2 * s) = α + 2 * β := by omega
    have a3 : 2 * (r + α) + (s + β) - (2 * r + s) = 2 * α + β := by omega
    rw [a1, a2, a3]
    rcases Nat.eq_zero_or_pos β with hβ0 | hβ
    · -- `v` is the integer `k + 1`
      have hsα : s * α = 1 := by rw [hdet'', hβ0, Nat.mul_zero]
      have hs : s = 1 := Nat.eq_one_of_mul_eq_one_right hsα
      have hα1 : α = 1 := Nat.eq_one_of_mul_eq_one_left hsα
      have c1 : r + α + (s + β) = r + 2 := by omega
      have c2 : r + α + 2 * (s + β) = r + 3 := by omega
      have c3 : 2 * (r + α) + (s + β) = 2 * (r + 1) + 1 := by omega
      have d1 : α + β = 1 := by omega
      have d2 : α + 2 * β = 1 := by omega
      have d3 : 2 * α + β = 2 := by omega
      rw [c1, c2, c3, d1, d2, d3, hirz_int, hirz_int, hirz_two]
      constructor <;> omega
    · -- induction hypothesis for `u' = (r + α)/α`, `v' = (s + β)/β`
      have hd : (s + β) * α = (r + α) * β + 1 := by
        have x1 : (s + β) * α = s * α + α * β := by ring
        have x2 : (r + α) * β = r * β + α * β := by ring
        omega
      obtain ⟨h1, h2⟩ := ih (α + β) (by omega) (r + α) α (s + β) β rfl hα hβ hd
      rw [h1, h2]
      constructor <;> omega

/-! ### The walk in the Stern–Brocot tree -/

/-- Appending a step to the path: a step to the right adds 1 to the Hirzebruch sum, a step to
the left adds 2. -/
lemma walk_append (w : List Bool) : ∀ (u v : ℕ × ℕ) (t : Bool),
    1 ≤ u.1 + u.2 → 1 ≤ v.1 + v.2 → v.1 * u.2 = u.1 * v.2 + 1 →
    hirzSum (walk u v (w ++ [t])).1 ((walk u v (w ++ [t])).1 + (walk u v (w ++ [t])).2) =
      hirzSum (walk u v w).1 ((walk u v w).1 + (walk u v w).2) + (bif t then 1 else 2) := by
  induction w with
  | nil =>
    intro u v t h1 h2 hdet
    obtain ⟨p1, g1⟩ := u
    obtain ⟨p2, g2⟩ := v
    dsimp only at h1 h2 hdet
    have hd : p2 * (p1 + g1) = p1 * (p2 + g2) + 1 := by
      have x1 : p2 * (p1 + g1) = p1 * p2 + p2 * g1 := by ring
      have x2 : p1 * (p2 + g2) = p1 * p2 + p1 * g2 := by ring
      omega
    obtain ⟨k1, k2⟩ := key _ p1 (p1 + g1) p2 (p2 + g2) rfl h1 h2 hd
    have d0 : p1 + p2 + (g1 + g2) = (p1 + g1) + (p2 + g2) := by ring
    cases t
    · show hirzSum (p1 + (p1 + p2)) (p1 + (p1 + p2) + (g1 + (g1 + g2))) =
        hirzSum (p1 + p2) (p1 + p2 + (g1 + g2)) + 2
      have n1 : p1 + (p1 + p2) = 2 * p1 + p2 := by ring
      have n2 : 2 * p1 + p2 + (g1 + (g1 + g2)) = 2 * (p1 + g1) + (p2 + g2) := by ring
      rw [n1, n2, d0]
      exact k2
    · show hirzSum (p1 + p2 + p2) (p1 + p2 + p2 + (g1 + g2 + g2)) =
        hirzSum (p1 + p2) (p1 + p2 + (g1 + g2)) + 1
      have n1 : p1 + p2 + p2 = p1 + 2 * p2 := by ring
      have n2 : p1 + 2 * p2 + (g1 + g2 + g2) = (p1 + g1) + 2 * (p2 + g2) := by ring
      rw [n1, n2, d0]
      exact k1
  | cons b w ih =>
    intro u v t h1 h2 hdet
    obtain ⟨p1, g1⟩ := u
    obtain ⟨p2, g2⟩ := v
    dsimp only at h1 h2 hdet
    cases b
    · have hd : (p1 + p2) * g1 = p1 * (g1 + g2) + 1 := by
        have x1 : (p1 + p2) * g1 = p1 * g1 + p2 * g1 := by ring
        have x2 : p1 * (g1 + g2) = p1 * g1 + p1 * g2 := by ring
        omega
      exact ih (p1, g1) (p1 + p2, g1 + g2) t h1 (by dsimp only; omega) hd
    · have hd : p2 * (g1 + g2) = (p1 + p2) * g2 + 1 := by
        have x1 : p2 * (g1 + g2) = p2 * g1 + p2 * g2 := by ring
        have x2 : (p1 + p2) * g2 = p1 * g2 + p2 * g2 := by ring
        omega
      exact ih (p1 + p2, g1 + g2) (p2, g2) t (by dsimp only; omega) h2 hd

lemma path_one : path 1 = [] := by
  rw [path]
  simp

lemma path_even (m : ℕ) (hm : 1 ≤ m) : path (2 * m) = path m ++ [false] := by
  rw [path]
  have h1 : ¬ 2 * m < 2 := by omega
  have h2 : 2 * m % 2 = 0 := by omega
  have h3 : 2 * m / 2 = m := by omega
  have h4 : ((0 : ℕ) == 1) = false := by decide
  rw [if_neg h1, h2, h3, h4]

lemma path_odd (m : ℕ) (hm : 1 ≤ m) : path (2 * m + 1) = path m ++ [true] := by
  rw [path]
  have h1 : ¬ 2 * m + 1 < 2 := by omega
  have h2 : (2 * m + 1) % 2 = 1 := by omega
  have h3 : (2 * m + 1) / 2 = m := by omega
  have h4 : ((1 : ℕ) == 1) = true := by decide
  rw [if_neg h1, h2, h3, h4]

/-- The Hirzebruch sum of the tree fraction with heap index `m`. -/
def G (m : ℕ) : ℕ :=
  hirzSum (walk (0, 1) (1, 0) (path m)).1
    ((walk (0, 1) (1, 0) (path m)).1 + (walk (0, 1) (1, 0) (path m)).2)

lemma G_one : G 1 = 3 := by
  unfold G
  rw [path_one]
  exact hirz_two 0

lemma G_even (m : ℕ) (hm : 1 ≤ m) : G (2 * m) = G m + 2 := by
  unfold G
  rw [path_even m hm]
  exact walk_append (path m) (0, 1) (1, 0) false (by norm_num) (by norm_num) (by norm_num)

lemma G_odd (m : ℕ) (hm : 1 ≤ m) : G (2 * m + 1) = G m + 1 := by
  unfold G
  rw [path_odd m hm]
  exact walk_append (path m) (0, 1) (1, 0) true (by norm_num) (by norm_num) (by norm_num)

lemma G_eq : ∀ n : ℕ, 2 ≤ n → G (n - 1) = f n + 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases Nat.lt_or_ge m 2 with h | h
      · have hm : m = 1 := by omega
        subst hm
        rw [f_even 1 le_rfl, f_one]
        exact G_one
      · have e : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
        have h2 := ih m (by omega) h
        rw [e, G_odd (m - 1) (by omega), h2, f_even m (by omega)]
    · have hm : 1 ≤ m := by omega
      have e : 2 * m + 1 - 1 = 2 * m := by omega
      have h2 := ih (m + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at h2
      rw [e, G_even m hm, h2, f_odd m hm]

end A061313Corrected

open OMA.S_oeis_a061313 A061313Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a061313.main := by
  intro n hn
  have h1 : sbFrac n = ((walk (0, 1) (1, 0) (path (n - 1))).1,
      (walk (0, 1) (1, 0) (path (n - 1))).1 + (walk (0, 1) (1, 0) (path (n - 1))).2) := by
    unfold sbFrac
    rw [if_neg (show ¬ n = 0 by omega), if_neg (show ¬ n = 1 by omega)]
  rw [h1, steps_eq n (by omega)]
  exact G_eq n hn

