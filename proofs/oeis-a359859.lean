import OMAStatements.S_oeis_a359859
import Mathlib

/-!
# A359859: the number of circles on the 2 x n grid is 4*A001859(n-1), for n ≥ 2

Fix a centre in column `i` and let `D = max(i, n-1-i)` be the largest horizontal distance from
it. The other points of its own row are at squared distances `h^2`, `1 ≤ h ≤ D`, and the points
of the other row at `h^2 + 1`, `0 ≤ h ≤ D`. The value `1 = 0^2 + 1` (the point above or below
the centre) is also `1^2`, and `h^2 = g^2 + 1` has no solution with `h, g ≥ 1`, so the centre
carries exactly `2D` distinct circles (`radii_eq`, `card_radii`; this needs `D ≥ 1`, i.e.
`n ≥ 2`). Summing over the `2n` centres gives `4 * Σ_{i<n} max(i, n-1-i)`, and
`Σ_{i<n} max(i, n-1-i) = n(n-1)/2 + floor(n^2/4) = A001859(n-1)` by induction in steps of two
(`sumD`).
-/

namespace A359859Corrected

open OMA.S_oeis_a359859

/-- The largest horizontal distance from column `i`. -/
def D (n i : ℕ) : ℕ := max i (n - 1 - i)

/-- The squared radii around a centre: `h^2` and `h^2 + 1` for `1 ≤ h ≤ D`. -/
lemma radii_eq (n : ℕ) (hn : 2 ≤ n) (b : Bool) (i : Fin n) :
    centerRadii (b, i) = (Finset.Icc 1 (D n i.val)).image (fun h => h ^ 2) ∪
      (Finset.Icc 1 (D n i.val)).image (fun h => h ^ 2 + 1) := by
  have hi := i.isLt
  ext r
  simp only [centerRadii, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
    Finset.mem_union, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨b', j⟩, hne, rfl⟩
    have hj := j.isLt
    have hh : horizontal i j ≤ D n i.val := by
      unfold horizontal D
      omega
    by_cases hb : b = b'
    · subst hb
      have hij : i.val ≠ j.val := by
        intro h
        exact hne (by rw [Fin.ext h])
      have h1 : 1 ≤ horizontal i j := by
        unfold horizontal
        omega
      left
      refine ⟨horizontal i j, ⟨h1, hh⟩, ?_⟩
      show horizontal i j ^ 2 = horizontal i j ^ 2 + if b = b then 0 else 1
      simp
    · by_cases h0 : horizontal i j = 0
      · left
        refine ⟨1, ⟨le_rfl, ?_⟩, ?_⟩
        · unfold D
          omega
        · show 1 ^ 2 = horizontal i j ^ 2 + if b = b' then 0 else 1
          rw [h0, if_neg hb]
          norm_num
      · right
        refine ⟨horizontal i j, ⟨by omega, hh⟩, ?_⟩
        show horizontal i j ^ 2 + 1 = horizontal i j ^ 2 + if b = b' then 0 else 1
        rw [if_neg hb]
  · rintro (⟨h, ⟨h1, hD⟩, rfl⟩ | ⟨h, ⟨h1, hD⟩, rfl⟩)
    · have hcase : h ≤ i.val ∨ i.val + h < n := by
        unfold D at hD
        omega
      rcases hcase with hc | hc
      · have hlt : i.val - h < n := by omega
        have hh : horizontal i (⟨i.val - h, hlt⟩ : Fin n) = h := by
          show (i.val - (i.val - h)) + ((i.val - h) - i.val) = h
          omega
        refine ⟨(b, ⟨i.val - h, hlt⟩), ?_, ?_⟩
        · intro heq
          have h2 : (⟨i.val - h, hlt⟩ : Fin n) = i := (Prod.ext_iff.mp heq).2
          have h3 : i.val - h = i.val := congrArg Fin.val h2
          omega
        · show horizontal i (⟨i.val - h, hlt⟩ : Fin n) ^ 2 + (if b = b then 0 else 1) = h ^ 2
          rw [hh]
          simp
      · have hh : horizontal i (⟨i.val + h, hc⟩ : Fin n) = h := by
          show (i.val - (i.val + h)) + ((i.val + h) - i.val) = h
          omega
        refine ⟨(b, ⟨i.val + h, hc⟩), ?_, ?_⟩
        · intro heq
          have h2 : (⟨i.val + h, hc⟩ : Fin n) = i := (Prod.ext_iff.mp heq).2
          have h3 : i.val + h = i.val := congrArg Fin.val h2
          omega
        · show horizontal i (⟨i.val + h, hc⟩ : Fin n) ^ 2 + (if b = b then 0 else 1) = h ^ 2
          rw [hh]
          simp
    · have hcase : h ≤ i.val ∨ i.val + h < n := by
        unfold D at hD
        omega
      have hbb : ¬ (b = !b) := by cases b <;> simp
      rcases hcase with hc | hc
      · have hlt : i.val - h < n := by omega
        have hh : horizontal i (⟨i.val - h, hlt⟩ : Fin n) = h := by
          show (i.val - (i.val - h)) + ((i.val - h) - i.val) = h
          omega
        refine ⟨(!b, ⟨i.val - h, hlt⟩), ?_, ?_⟩
        · intro heq
          exact hbb (Prod.ext_iff.mp heq).1.symm
        · show horizontal i (⟨i.val - h, hlt⟩ : Fin n) ^ 2 + (if b = !b then 0 else 1) = h ^ 2 + 1
          rw [hh, if_neg hbb]
      · have hh : horizontal i (⟨i.val + h, hc⟩ : Fin n) = h := by
          show (i.val - (i.val + h)) + ((i.val + h) - i.val) = h
          omega
        refine ⟨(!b, ⟨i.val + h, hc⟩), ?_, ?_⟩
        · intro heq
          exact hbb (Prod.ext_iff.mp heq).1.symm
        · show horizontal i (⟨i.val + h, hc⟩ : Fin n) ^ 2 + (if b = !b then 0 else 1) = h ^ 2 + 1
          rw [hh, if_neg hbb]

lemma card_radii (n : ℕ) (hn : 2 ≤ n) (b : Bool) (i : Fin n) :
    (centerRadii (b, i)).card = 2 * D n i.val := by
  have inj1 : Function.Injective (fun h : ℕ => h ^ 2) := Nat.pow_left_injective (by norm_num)
  have inj2 : Function.Injective (fun h : ℕ => h ^ 2 + 1) := fun x y hxy =>
    inj1 (by simpa using hxy)
  have hdisj : Disjoint ((Finset.Icc 1 (D n i.val)).image (fun h => h ^ 2))
      ((Finset.Icc 1 (D n i.val)).image (fun h => h ^ 2 + 1)) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hr1
    obtain ⟨g, hg, heq⟩ := Finset.mem_image.mp hr2
    have hg1 := (Finset.mem_Icc.mp hg).1
    have heq' : g ^ 2 + 1 = h ^ 2 := heq
    rcases lt_or_ge g h with hlt | hge
    · nlinarith
    · nlinarith
  rw [radii_eq n hn, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ inj1,
    Finset.card_image_of_injective _ inj2, Nat.card_Icc]
  omega

lemma sumD (n : ℕ) : ∑ i ∈ Finset.range n, D n i = n * (n - 1) / 2 + n ^ 2 / 4 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [D]
  | more n ih _ =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have h1 : ∀ i ∈ Finset.range n, D (n + 2) (i + 1) = D n i + 1 := by
      intro i hi
      have := Finset.mem_range.mp hi
      unfold D
      omega
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ih]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have e0 : D (n + 2) 0 = n + 1 := by unfold D; omega
    have e1 : D (n + 2) (n + 1) = n + 1 := by unfold D; omega
    rw [e0, e1]
    have a1 : (n + 2) * (n + 2 - 1) / 2 = n * (n - 1) / 2 + (2 * n + 1) := by
      have : (n + 2) * (n + 2 - 1) = n * (n - 1) + 2 * (2 * n + 1) := by
        rcases n with _ | m
        · rfl
        · have e : m + 1 + 2 - 1 = m + 2 := by omega
          have e' : m + 1 - 1 = m := by omega
          rw [e, e']
          ring
      rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
    have a2 : (n + 2) ^ 2 / 4 = n ^ 2 / 4 + (n + 1) := by
      have : (n + 2) ^ 2 = n ^ 2 + 4 * (n + 1) := by ring
      rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
    rw [a1, a2]
    ring


end A359859Corrected

open OMA.S_oeis_a359859 A359859Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a359859.main := by
  unfold Conjecture
  intro n hn
  unfold circles
  rw [Finset.card_sigma]
  have h1 : ∀ c : Center n, (centerRadii c).card = 2 * D n c.2.val :=
    fun ⟨b, i⟩ => card_radii n hn b i
  rw [Finset.sum_congr rfl (fun c _ => h1 c), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => D n i) n, sumD]
  unfold a001859
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have : (m + 1) * m = m * (m + 1) := by ring
  rw [this]
  ring
