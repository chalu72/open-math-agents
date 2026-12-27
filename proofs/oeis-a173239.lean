import OMAStatements.S_oeis_a173239

import Mathlib

/-!
# A173239 / A173238: the first and the third conjecture

First conjecture: removing one part equal to k gives numParts k m = numParts k (m − k) + p(m − k) for k ≤ m, and
the row sums satisfy the same recurrence. Third conjecture: write G_m = Σ_{m ∣ i} x^i, so ∏_m G_m = P(x) and
A_k(x) = ∏_m G_m^(ruler k m). Since ruler k m = 1 for k ∤ m and ruler k (km) = ruler k m + 1, A_k(x) = P(x) ·
∏_m G_(km)^(ruler k m) = P(x) · A_k(x^k). All products are truncated, which does not change the coefficients
compared.
-/

namespace OeisA173239Corrected
open OMA.S_oeis_a173239

theorem p481_np_small (k m : ℕ) (h : m < k) : numParts k m = 0 := by
  unfold numParts
  apply Finset.sum_eq_zero
  intro π _
  apply Multiset.count_eq_zero_of_notMem
  intro hmem
  have := Nat.Partition.le_of_mem_parts hmem
  omega

theorem p481_np_rec (k m : ℕ) (hk : 1 ≤ k) (hm : k ≤ m) :
    numParts k m = numParts k (m - k) + p (m - k) := by
  classical
  unfold numParts p
  have h1 : ∑ π : Nat.Partition m, π.parts.count k
      = ∑ π ∈ Finset.univ.filter (fun π : Nat.Partition m => k ∈ π.parts), π.parts.count k := by
    symm
    apply Finset.sum_filter_of_ne
    intro π _ hne
    by_contra hmem
    exact hne (Multiset.count_eq_zero_of_notMem hmem)
  have h2 : ∑ π ∈ Finset.univ.filter (fun π : Nat.Partition m => k ∈ π.parts), π.parts.count k
      = ∑ π : {π : Nat.Partition m // k ∈ π.parts}, π.1.parts.count k := by
    apply Finset.sum_subtype
    intro x
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ x, h⟩⟩
  have h3 : ∑ π : {π : Nat.Partition m // k ∈ π.parts}, π.1.parts.count k
      = ∑ σ : Nat.Partition (m - k),
          (((Nat.Partition.partitionWithPartEquiv hk hm).symm σ).1.parts.count k) :=
    (Equiv.sum_comp (Nat.Partition.partitionWithPartEquiv hk hm).symm
      (fun π : {π : Nat.Partition m // k ∈ π.parts} => π.1.parts.count k)).symm
  rw [h1, h2, h3]
  have h4 : ∀ σ : Nat.Partition (m - k),
      (((Nat.Partition.partitionWithPartEquiv hk hm).symm σ).1.parts.count k) = σ.parts.count k + 1 := by
    intro σ
    rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts, Multiset.count_cons_self]
  rw [Finset.sum_congr rfl (fun σ _ => h4 σ), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one]

theorem p481_rowSum (k : ℕ) (hk : 1 ≤ k) : ∀ n : ℕ, rowSum k n = numParts k n + p n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < k
    · rw [p481_np_small k n hn]
      unfold rowSum T
      rw [Nat.div_eq_of_lt hn, Finset.sum_range_one, Nat.mul_zero, Nat.sub_zero, Nat.zero_add]
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + k := ⟨n - k, by omega⟩
      have ih' := ih n' (by omega)
      have hrec := p481_np_rec k (n' + k) hk (by omega)
      rw [Nat.add_sub_cancel] at hrec
      have hsplit : rowSum k (n' + k) = rowSum k n' + p (n' + k) := by
        unfold rowSum T
        rw [Nat.add_div_right n' (by omega : 0 < k), Finset.sum_range_succ', Nat.mul_zero, Nat.sub_zero]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        congr 1
        rw [Nat.mul_succ, Nat.add_sub_add_right]
      rw [hsplit, ih', hrec]

theorem p481_first : ∀ k n : ℕ, 1 ≤ k → rowSum k n = numParts k (n + k) := by
  intro k n hk
  have hrec := p481_np_rec k (n + k) hk (by omega)
  rw [Nat.add_sub_cancel] at hrec
  rw [hrec, p481_rowSum k hk n]

noncomputable def p481_G (m : ℕ) : PowerSeries ℕ := PowerSeries.mk fun i => if m ∣ i then (1 : ℕ) else 0

noncomputable def p481_B (k N : ℕ) : PowerSeries ℕ :=
  ∏ i ∈ Finset.range N, p481_G (i + 1) ^ ruler k (i + 1)

def p481_eqv (d : ℕ) (f g : PowerSeries ℕ) : Prop :=
  ∀ j : ℕ, j ≤ d → PowerSeries.coeff j f = PowerSeries.coeff j g

theorem p481_coeff_G (m j : ℕ) : PowerSeries.coeff j (p481_G m) = if m ∣ j then 1 else 0 := by
  unfold p481_G
  rw [PowerSeries.coeff_mk]

theorem p481_mk_G (m : ℕ) (inst : ∀ i : ℕ, Decidable (m ∣ i)) :
    (PowerSeries.mk fun i => @ite ℕ (m ∣ i) (inst i) (1 : ℕ) 0) = p481_G m := by
  apply PowerSeries.ext
  intro j
  rw [p481_coeff_G, PowerSeries.coeff_mk]
  by_cases h : m ∣ j
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

theorem p481_eqv_refl (d : ℕ) (f : PowerSeries ℕ) : p481_eqv d f f := fun _ _ => rfl

theorem p481_eqv_mul (d : ℕ) {f f' g g' : PowerSeries ℕ} (h1 : p481_eqv d f f') (h2 : p481_eqv d g g') :
    p481_eqv d (f * g) (f' * g') := by
  intro j hj
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [h1 x.1 (by omega), h2 x.2 (by omega)]

theorem p481_eqv_pow (d : ℕ) {f g : PowerSeries ℕ} (h : p481_eqv d f g) (e : ℕ) :
    p481_eqv d (f ^ e) (g ^ e) := by
  induction e with
  | zero => rw [pow_zero, pow_zero]; exact p481_eqv_refl d 1
  | succ e ih => rw [pow_succ, pow_succ]; exact p481_eqv_mul d ih h

theorem p481_eqv_prod_one (d : ℕ) (s : Finset ℕ) (h : ℕ → PowerSeries ℕ)
    (hh : ∀ i ∈ s, p481_eqv d (h i) 1) : p481_eqv d (∏ i ∈ s, h i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact p481_eqv_refl d 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h3 := p481_eqv_mul d (hh a (Finset.mem_insert_self a s))
      (ih (fun i hi => hh i (Finset.mem_insert_of_mem hi)))
    rwa [one_mul] at h3

theorem p481_G_eqv_one (d m : ℕ) (h : d < m) : p481_eqv d (p481_G m) 1 := by
  intro j hj
  rw [p481_coeff_G, PowerSeries.coeff_one]
  by_cases hj0 : j = 0
  · subst hj0
    rw [if_pos (dvd_zero m), if_pos rfl]
  · rw [if_neg hj0, if_neg]
    intro hd
    have h5 := Nat.le_of_dvd (by omega) hd
    omega

theorem p481_stab_range (d : ℕ) (h : ℕ → PowerSeries ℕ) (hh : ∀ i : ℕ, d ≤ i → p481_eqv d (h i) 1)
    (N : ℕ) (hN : d ≤ N) : p481_eqv d (∏ i ∈ Finset.range N, h i) (∏ i ∈ Finset.range d, h i) := by
  induction N, hN using Nat.le_induction with
  | base => exact p481_eqv_refl d _
  | succ N hN ih =>
    rw [Finset.prod_range_succ]
    have h3 := p481_eqv_mul d ih (hh N hN)
    rwa [mul_one] at h3

theorem p481_stab_finset (d : ℕ) (h : ℕ → PowerSeries ℕ) (hh : ∀ i : ℕ, d ≤ i → p481_eqv d (h i) 1)
    (N : ℕ) (hN : d ≤ N) (s : Finset ℕ) (hs : Finset.range N ⊆ s) :
    p481_eqv d (∏ i ∈ s, h i) (∏ i ∈ Finset.range N, h i) := by
  classical
  rw [← Finset.prod_sdiff hs]
  have h1 : p481_eqv d (∏ i ∈ s \ Finset.range N, h i) 1 := by
    apply p481_eqv_prod_one
    intro i hi
    have h6 := (Finset.mem_sdiff.mp hi).2
    rw [Finset.mem_range] at h6
    exact hh i (by omega)
  have h3 := p481_eqv_mul d h1 (p481_eqv_refl d (∏ i ∈ Finset.range N, h i))
  rwa [one_mul] at h3

theorem p481_Icc_range (f : ℕ → PowerSeries ℕ) (n : ℕ) :
    ∏ m ∈ Finset.Icc 1 n, f m = ∏ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty, Finset.prod_range_zero]
  | succ n ih => rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_range_succ, ih]

theorem p481_A_eq (k n : ℕ) : A k n = PowerSeries.coeff n (p481_B k n) := by
  have h1 : A k n = PowerSeries.coeff n (∏ m ∈ Finset.Icc 1 n, p481_G m ^ ruler k m) := by
    unfold A
    refine congrArg (PowerSeries.coeff n) (Finset.prod_congr rfl ?_)
    intro m _
    exact congrArg (fun g => g ^ ruler k m) (p481_mk_G m _)
  exact h1.trans (congrArg (PowerSeries.coeff n) (p481_Icc_range (fun m => p481_G m ^ ruler k m) n))

theorem p481_B_factor (k d i : ℕ) (hi : d ≤ i) : p481_eqv d (p481_G (i + 1) ^ ruler k (i + 1)) 1 := by
  have h3 := p481_eqv_pow d (p481_G_eqv_one d (i + 1) (by omega)) (ruler k (i + 1))
  rwa [one_pow] at h3

theorem p481_coeff_B (k j N : ℕ) (h : j ≤ N) : PowerSeries.coeff j (p481_B k N) = A k j := by
  rw [p481_A_eq]
  exact p481_stab_range j (fun i => p481_G (i + 1) ^ ruler k (i + 1)) (fun i hi => p481_B_factor k j i hi)
    N h j le_rfl

open scoped PowerSeries.WithPiTopology in
theorem p481_F_eq (i : ℕ) (t : ℕ → PowerSeries ℕ) (hs : Summable t)
    (ht : ∀ j : ℕ, t j = (PowerSeries.X : PowerSeries ℕ) ^ ((i + 1) * (j + 1))) :
    (1 : PowerSeries ℕ) + ∑' j : ℕ, t j = p481_G (i + 1) := by
  apply PowerSeries.ext
  intro n
  rw [map_add, hs.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff _ _)]
  simp only [ht, PowerSeries.coeff_X_pow, PowerSeries.coeff_one, p481_coeff_G]
  by_cases hd : (i + 1) ∣ n
  · obtain ⟨q, rfl⟩ := hd
    rw [if_pos (Dvd.intro q rfl)]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · have h0 : ∀ j : ℕ, (if (i + 1) * 0 = (i + 1) * (j + 1) then (1 : ℕ) else 0) = 0 := by
        intro j
        apply if_neg
        intro h
        have h2 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) h
        omega
      rw [if_pos (Nat.mul_zero _), tsum_congr h0, tsum_zero, Nat.add_zero]
    · rw [if_neg (Nat.mul_ne_zero (Nat.succ_ne_zero i) (by omega)), zero_add, tsum_eq_single (q - 1)]
      · apply if_pos
        congr 1
        omega
      · intro b hb
        apply if_neg
        intro h
        have h2 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) h
        omega
  · have h0 : ∀ j : ℕ, (if n = (i + 1) * (j + 1) then (1 : ℕ) else 0) = 0 := by
      intro j
      apply if_neg
      intro h
      exact hd (Dvd.intro (j + 1) h.symm)
    have hn : n ≠ 0 := by
      rintro rfl
      exact hd (dvd_zero _)
    rw [if_neg hd, if_neg hn, tsum_congr h0, tsum_zero, Nat.add_zero]

open scoped PowerSeries.WithPiTopology in
theorem p481_coeff_P (d N : ℕ) (h : d ≤ N) :
    PowerSeries.coeff d (∏ i ∈ Finset.range N, p481_G (i + 1)) = p d := by
  have hfun : (fun i : ℕ => p481_G (i + 1)) = _ := funext fun i =>
    (p481_F_eq i _ (Nat.Partition.summable_genFun_term (fun _ _ => (1 : ℕ)) i) (fun j => one_smul ℕ _)).symm
  have hp : HasProd (fun i : ℕ => p481_G (i + 1)) (Nat.Partition.genFun (fun _ _ => (1 : ℕ))) := by
    rw [hfun]
    exact Nat.Partition.hasProd_genFun (fun _ _ => (1 : ℕ))
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at hp
  have hd := hp d
  rw [nhds_discrete, Filter.tendsto_pure, SummationFilter.unconditional_filter, Filter.eventually_atTop] at hd
  obtain ⟨s0, hs0⟩ := hd
  have h1 := hs0 (s0 ∪ Finset.range N) Finset.subset_union_left
  have h2 := p481_stab_finset d (fun i => p481_G (i + 1)) (fun i hi => p481_G_eqv_one d (i + 1) (by omega))
    N h (s0 ∪ Finset.range N) Finset.subset_union_right d le_rfl
  rw [← h2, h1, Nat.Partition.coeff_genFun]
  unfold p
  have h3 : ∀ π : Nat.Partition d, π.parts.toFinsupp.prod (fun _ _ => (1 : ℕ)) = 1 := by
    intro π
    unfold Finsupp.prod
    exact Finset.prod_const_one
  rw [Finset.sum_congr rfl (fun π _ => h3 π), Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

theorem p481_v_mul (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) :
    padicValNat k (k * m) = padicValNat k m + 1 := by
  have hk1 : k ≠ 1 := by omega
  have hm0 : m ≠ 0 := by omega
  have hkm : k * m ≠ 0 := Nat.mul_ne_zero (by omega) hm0
  apply le_antisymm
  · have h1 : k ^ padicValNat k (k * m) ∣ k * m := (padicValNat_dvd_iff_le_of_ne_one hk1 hkm).mpr le_rfl
    rcases Nat.eq_zero_or_pos (padicValNat k (k * m)) with h0 | hpos
    · omega
    · obtain ⟨e, he⟩ : ∃ e, padicValNat k (k * m) = e + 1 := ⟨padicValNat k (k * m) - 1, by omega⟩
      rw [he, pow_succ'] at h1
      have h2 : k ^ e ∣ m := (Nat.mul_dvd_mul_iff_left (by omega)).mp h1
      have h3 := (padicValNat_dvd_iff_le_of_ne_one hk1 hm0).mp h2
      omega
  · apply (padicValNat_dvd_iff_le_of_ne_one hk1 hkm).mp
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left k ((padicValNat_dvd_iff_le_of_ne_one hk1 hm0).mpr le_rfl)

theorem p481_prod_block (k : ℕ) (hk : 1 ≤ k) (c : ℕ → PowerSeries ℕ) (hc : ∀ m : ℕ, ¬ k ∣ m → c m = 1) :
    ∀ M : ℕ, ∏ i ∈ Finset.range (k * M), c (i + 1) = ∏ i ∈ Finset.range M, c (k * (i + 1)) := by
  intro M
  induction M with
  | zero => rw [Nat.mul_zero, Finset.prod_range_zero, Finset.prod_range_zero]
  | succ M ih =>
    rw [Nat.mul_succ, Finset.prod_range_add, ih, Finset.prod_range_succ]
    congr 1
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Finset.prod_range_succ, Finset.prod_eq_one, one_mul]
    · congr 1
    · intro x hx
      rw [Finset.mem_range] at hx
      apply hc
      intro hdvd
      have h2 : (k' + 1) ∣ (x + 1) := (Nat.dvd_add_right (Dvd.intro M rfl)).mp hdvd
      have h3 := Nat.le_of_dvd (by omega) h2
      omega

theorem p481_B_split (k M : ℕ) (hk : 2 ≤ k) :
    p481_B k (k * M) = (∏ i ∈ Finset.range (k * M), p481_G (i + 1))
      * ∏ i ∈ Finset.range M, p481_G (k * (i + 1)) ^ ruler k (i + 1) := by
  unfold p481_B ruler
  have h1 : ∀ i : ℕ, p481_G (i + 1) ^ (padicValNat k (i + 1) + 1)
      = p481_G (i + 1) * p481_G (i + 1) ^ padicValNat k (i + 1) := fun i => pow_succ' _ _
  rw [Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_mul_distrib]
  congr 1
  have h2 := p481_prod_block k (by omega) (fun m => p481_G m ^ padicValNat k m)
    (fun m hm => by rw [padicValNat.eq_zero_of_not_dvd hm, pow_zero]) M
  rw [h2]
  apply Finset.prod_congr rfl
  intro i _
  rw [p481_v_mul k (i + 1) hk (by omega)]

theorem p481_map_G (k m : ℕ) (hk : k ≠ 0) :
    PowerSeries.map (Nat.castRingHom ℤ) (p481_G (k * m))
      = PowerSeries.expand k hk (PowerSeries.map (Nat.castRingHom ℤ) (p481_G m)) := by
  apply PowerSeries.ext
  intro i
  rw [PowerSeries.coeff_map, p481_coeff_G, PowerSeries.coeff_expand]
  by_cases h1 : k ∣ i
  · obtain ⟨q, rfl⟩ := h1
    rw [if_pos (Dvd.intro q rfl), Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero hk), PowerSeries.coeff_map,
      p481_coeff_G]
    by_cases h2 : m ∣ q
    · rw [if_pos h2, if_pos (Nat.mul_dvd_mul_left k h2)]
    · rw [if_neg h2, if_neg (fun h => h2 ((Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hk)).mp h))]
  · rw [if_neg h1, if_neg (fun h => h1 (dvd_trans (Dvd.intro m rfl) h))]
    exact map_zero _

theorem p481_map_E (k M : ℕ) (hk : k ≠ 0) :
    PowerSeries.map (Nat.castRingHom ℤ) (∏ i ∈ Finset.range M, p481_G (k * (i + 1)) ^ ruler k (i + 1))
      = PowerSeries.expand k hk (PowerSeries.map (Nat.castRingHom ℤ) (p481_B k M)) := by
  unfold p481_B
  simp only [map_prod, map_pow, p481_map_G k _ hk]

theorem p481_coeff_E (k M b : ℕ) (hk : 2 ≤ k) :
    PowerSeries.coeff b (∏ i ∈ Finset.range M, p481_G (k * (i + 1)) ^ ruler k (i + 1))
      = if k ∣ b then PowerSeries.coeff (b / k) (p481_B k M) else 0 := by
  have hk0 : k ≠ 0 := by omega
  have hinj : Function.Injective (Nat.castRingHom ℤ) := Nat.cast_injective
  have h := congrArg (PowerSeries.coeff b) (p481_map_E k M hk0)
  rw [PowerSeries.coeff_map, PowerSeries.coeff_expand] at h
  by_cases hd : k ∣ b
  · rw [if_pos hd] at h
    rw [if_pos hd]
    rw [PowerSeries.coeff_map] at h
    exact hinj h
  · rw [if_neg hd] at h
    rw [if_neg hd]
    exact hinj (h.trans (map_zero _).symm)

theorem p481_sum_dvd (k n : ℕ) (hk : 0 < k) (F : ℕ → ℕ) :
    ∑ b ∈ Finset.range (n + 1), (if k ∣ b then F b else 0) = ∑ j ∈ Finset.range (n / k + 1), F (k * j) := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_nbij (fun j => k * j)
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    have h1 : k * j ≤ k * (n / k) := Nat.mul_le_mul_left k (by omega)
    have h2 := Nat.mul_div_le n k
    exact ⟨by omega, Dvd.intro j rfl⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hk hab
  · intro b hb
    have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
    obtain ⟨q, rfl⟩ := hb'.2
    have h1 := Finset.mem_range.mp hb'.1
    have h2 : q ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; omega)
    exact ⟨q, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩
  · intro j _
    rfl

theorem p481_third : ∀ k n : ℕ, 2 ≤ k → ∑ j ∈ Finset.range (n / k + 1), T k n j * A k j = A k n := by
  intro k n hk
  have hkn : n ≤ k * n := Nat.le_mul_of_pos_left n (by omega)
  rw [← p481_coeff_B k n (k * n) hkn, p481_B_split k n hk,
    mul_comm (∏ i ∈ Finset.range (k * n), p481_G (i + 1)), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hterm : ∀ b ∈ Finset.range n.succ,
      PowerSeries.coeff b (∏ i ∈ Finset.range n, p481_G (k * (i + 1)) ^ ruler k (i + 1))
        * PowerSeries.coeff (n - b) (∏ i ∈ Finset.range (k * n), p481_G (i + 1))
      = if k ∣ b then PowerSeries.coeff (b / k) (p481_B k n) * p (n - b) else 0 := by
    intro b _
    rw [p481_coeff_E k n b hk, p481_coeff_P (n - b) (k * n) (by omega), ite_mul, zero_mul]
  rw [Finset.sum_congr rfl hterm,
    p481_sum_dvd k n (by omega) (fun b => PowerSeries.coeff (b / k) (p481_B k n) * p (n - b))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hjn : j ≤ n := le_trans (Nat.le_of_lt_succ hj) (Nat.div_le_self n k)
  show T k n j * A k j = PowerSeries.coeff (k * j / k) (p481_B k n) * p (n - k * j)
  rw [Nat.mul_div_cancel_left j (by omega), p481_coeff_B k j n hjn]
  exact mul_comm (T k n j) (A k j)

end OeisA173239Corrected

open OMA.S_oeis_a173239 OeisA173239Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a173239.main := by
  exact ⟨p481_first, p481_third⟩
