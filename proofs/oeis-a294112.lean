import OMAStatements.S_oeis_a294112

import Mathlib

/-!
# A294112: infinitely many practical Pythagorean triples with gcd 4 and with gcd 6

Subset sums: a finite set A is complete (every k ≤ ΣA is a subset sum) iff every a in A is at most 1 plus the sum of
the smaller elements (`p297_complete_of_gap`, `p297_gap_of_complete`).
Lemma P: M practical, p prime, p ≤ σ(M) + 1 imply pM practical. Lemma Q: M practical, 0 < n ≤ M + 1 imply Mn
practical (induction on n, peeling the least prime factor).
Family: x = 2^(3^k), g = 4 or 6, the triple (g(x² − 1), 2gx, g(x² + 1)); it is Pythagorean with gcd g since x is
even. Passing from x to x³: x⁶ − 1 = (x² − 1)(x² + x + 1)(x² − x + 1) and, with u² = 2x,
x⁶ + 1 = (x² + 1)(x² + ux + x + u + 1)(x² − ux + x − u + 1); each new factor is at most the number it multiplies,
plus 1, so Lemma Q applies twice. The bases g·3, g·4, g·5 are practical by Lemma Q from g.
The hypotenuses are strictly increasing in k, which gives both infinitude statements.
-/

namespace OeisA294112Corrected
open OMA.S_oeis_a294112

-- A finite set of naturals is complete if every k up to its total is a subset sum.
def p297Complete (A : Finset ℕ) : Prop :=
  ∀ k : ℕ, k ≤ ∑ d ∈ A, d → ∃ s : Finset ℕ, s ⊆ A ∧ ∑ d ∈ s, d = k

-- Gap condition: every element is at most one more than the sum of the smaller elements.
def p297Gap (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, a ≤ (∑ b ∈ A.filter (fun b => b < a), b) + 1

theorem p297_complete_of_gap (A : Finset ℕ) : p297Gap A → p297Complete A := by
  refine Finset.induction_on_max A ?_ ?_
  · intro _ k hk
    rw [Finset.sum_empty] at hk
    refine ⟨∅, Finset.Subset.refl _, ?_⟩
    rw [Finset.sum_empty]
    omega
  · intro a B hB ih hgap k hk
    have haB : a ∉ B := fun h => lt_irrefl a (hB a h)
    have hfa : (insert a B).filter (fun b => b < a) = B := by
      ext b
      rw [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h | h, h2⟩
        · omega
        · exact h
      · intro h
        exact ⟨Or.inr h, hB b h⟩
    have ha : a ≤ (∑ b ∈ B, b) + 1 := by
      have h1 := hgap a (Finset.mem_insert_self a B)
      rw [hfa] at h1
      exact h1
    have hgB : p297Gap B := by
      intro c hc
      have h1 := hgap c (Finset.mem_insert_of_mem hc)
      have h2 : (insert a B).filter (fun b => b < c) = B.filter (fun b => b < c) := by
        ext b
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨h | h, h2⟩
          · have h3 := hB c hc
            omega
          · exact ⟨h, h2⟩
        · rintro ⟨h, h2⟩
          exact ⟨Or.inr h, h2⟩
      rw [h2] at h1
      exact h1
    rw [Finset.sum_insert haB] at hk
    by_cases hkB : k ≤ ∑ b ∈ B, b
    · obtain ⟨s, hs, hsum⟩ := ih hgB k hkB
      exact ⟨s, hs.trans (Finset.subset_insert a B), hsum⟩
    · obtain ⟨s, hs, hsum⟩ := ih hgB (k - a) (by omega)
      have has : a ∉ s := fun h => haB (hs h)
      refine ⟨insert a s, Finset.insert_subset_insert a hs, ?_⟩
      rw [Finset.sum_insert has, hsum]
      omega

theorem p297_low_sum (A : Finset ℕ) (hA : p297Complete A) (t : ℕ)
    (ht : t ≤ (∑ d ∈ A, d) + 1) : t ≤ (∑ b ∈ A.filter (fun b => b < t), b) + 1 := by
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · omega
  · obtain ⟨s, hs, hsum⟩ := hA (t - 1) (by omega)
    have hsub : s ⊆ A.filter (fun b => b < t) := by
      intro b hb
      rw [Finset.mem_filter]
      refine ⟨hs hb, ?_⟩
      have h1 : b ≤ ∑ d ∈ s, d :=
        Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hb
      omega
    have h2 : ∑ d ∈ s, d ≤ ∑ b ∈ A.filter (fun b => b < t), b :=
      Finset.sum_le_sum_of_subset hsub
    omega

theorem p297_gap_of_complete (A : Finset ℕ) (hA : p297Complete A) : p297Gap A := by
  intro a ha
  have h1 : a ≤ ∑ d ∈ A, d :=
    Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) ha
  exact p297_low_sum A hA a (by omega)

-- Lemma P: a practical number times a prime not exceeding sigma + 1 is practical.
theorem p297_lemmaP (M p : ℕ) (hM : Practical M) (hp : Nat.Prime p)
    (hle : p ≤ (∑ d ∈ M.divisors, d) + 1) : Practical (p * M) := by
  have hM0 : 0 < M := hM.1
  have hpM0 : p * M ≠ 0 := Nat.mul_ne_zero hp.pos.ne' hM0.ne'
  have hgapM : p297Gap M.divisors := p297_gap_of_complete _ hM.2
  have hlow : p ≤ (∑ b ∈ M.divisors.filter (fun b => b < p), b) + 1 :=
    p297_low_sum _ hM.2 p hle
  have hsubD : M.divisors ⊆ (p * M).divisors :=
    Nat.divisors_subset_of_dvd hpM0 (Dvd.intro_left p rfl)
  refine ⟨Nat.pos_of_ne_zero hpM0, p297_complete_of_gap _ ?_⟩
  intro d hd
  rw [Nat.mem_divisors] at hd
  by_cases hdM : d ∣ M
  · have hdmem : d ∈ M.divisors := Nat.mem_divisors.mpr ⟨hdM, hM0.ne'⟩
    have h1 := hgapM d hdmem
    have h2 : M.divisors.filter (fun b => b < d) ⊆ (p * M).divisors.filter (fun b => b < d) :=
      Finset.filter_subset_filter _ hsubD
    have h3 : ∑ b ∈ M.divisors.filter (fun b => b < d), b
        ≤ ∑ b ∈ (p * M).divisors.filter (fun b => b < d), b :=
      Finset.sum_le_sum_of_subset h2
    omega
  · have hpd : p ∣ d := by
      by_contra hnd
      have hcop : Nat.Coprime d p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd).symm
      exact hdM (Nat.Coprime.dvd_of_dvd_mul_left hcop hd.1)
    obtain ⟨d1, rfl⟩ := hpd
    have hd1M : d1 ∣ M := Nat.dvd_of_mul_dvd_mul_left hp.pos hd.1
    have hd1mem : d1 ∈ M.divisors := Nat.mem_divisors.mpr ⟨hd1M, hM0.ne'⟩
    have hd1pos : 0 < d1 := Nat.pos_of_mem_divisors hd1mem
    have h1 := hgapM d1 hd1mem
    have hS1 : (M.divisors.filter (fun b => b < d1)).image (fun b => p * b) ⊆
        (p * M).divisors.filter (fun b => b < p * d1) := by
      intro c hc
      rw [Finset.mem_image] at hc
      obtain ⟨b, hb, rfl⟩ := hc
      rw [Finset.mem_filter] at hb ⊢
      exact ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left p (Nat.dvd_of_mem_divisors hb.1), hpM0⟩,
        Nat.mul_lt_mul_of_pos_left hb.2 hp.pos⟩
    have hS2 : M.divisors.filter (fun b => b < p) ⊆
        (p * M).divisors.filter (fun b => b < p * d1) := by
      intro c hc
      rw [Finset.mem_filter] at hc ⊢
      refine ⟨hsubD hc.1, ?_⟩
      have h5 : p * 1 ≤ p * d1 := Nat.mul_le_mul_left p hd1pos
      omega
    have hdisj : Disjoint ((M.divisors.filter (fun b => b < d1)).image (fun b => p * b))
        (M.divisors.filter (fun b => b < p)) := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      rw [Finset.mem_image] at hc1
      obtain ⟨b, hb, rfl⟩ := hc1
      rw [Finset.mem_filter] at hb hc2
      have hbpos : 0 < b := Nat.pos_of_mem_divisors hb.1
      have h5 : p * 1 ≤ p * b := Nat.mul_le_mul_left p hbpos
      omega
    have hsum1 : ∑ c ∈ (M.divisors.filter (fun b => b < d1)).image (fun b => p * b), c
        = p * ∑ b ∈ M.divisors.filter (fun b => b < d1), b := by
      rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h), Finset.mul_sum]
    have hU : ∑ c ∈ (M.divisors.filter (fun b => b < d1)).image (fun b => p * b) ∪
          M.divisors.filter (fun b => b < p), c
        ≤ ∑ c ∈ (p * M).divisors.filter (fun b => b < p * d1), c :=
      Finset.sum_le_sum_of_subset (Finset.union_subset hS1 hS2)
    rw [Finset.sum_union hdisj, hsum1] at hU
    have h4 : p * d1 ≤ p * ((∑ b ∈ M.divisors.filter (fun b => b < d1), b) + 1) :=
      Nat.mul_le_mul_left p h1
    rw [Nat.mul_add, Nat.mul_one] at h4
    omega

-- Lemma Q: a practical number M times any n with 0 < n <= M + 1 is practical.
theorem p297_lemmaQ (M : ℕ) (hM : Practical M) :
    ∀ n : ℕ, 0 < n → n ≤ M + 1 → Practical (M * n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hle
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · have h1 : n = 1 := by omega
      rw [h1, Nat.mul_one]
      exact hM
    · obtain ⟨p, hp, n1, hn1⟩ : ∃ p, Nat.Prime p ∧ ∃ n1, n = p * n1 :=
        ⟨n.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd n⟩
      have hp2 : 2 ≤ p := hp.two_le
      have hn1pos : 0 < n1 := by
        rcases Nat.eq_zero_or_pos n1 with h | h
        · rw [h, Nat.mul_zero] at hn1
          omega
        · exact h
      have h3 : 2 * n1 ≤ p * n1 := Nat.mul_le_mul_right n1 hp2
      have h4 : p * 1 ≤ p * n1 := Nat.mul_le_mul_left p hn1pos
      have hP1 : Practical (M * n1) := ih n1 (by omega) hn1pos (by omega)
      have hM0 : 0 < M := hM.1
      have hmem : M * n1 ∈ (M * n1).divisors :=
        Nat.mem_divisors_self _ (Nat.mul_ne_zero hM0.ne' hn1pos.ne')
      have hsig : M * n1 ≤ ∑ d ∈ (M * n1).divisors, d :=
        Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hmem
      have hMn1 : M * 1 ≤ M * n1 := Nat.mul_le_mul_left M hn1pos
      have key : Practical (p * (M * n1)) := p297_lemmaP (M * n1) p hP1 hp (by omega)
      have e : M * n = p * (M * n1) := by
        rw [hn1]
        ring
      rw [e]
      exact key

theorem p297_practical_one : Practical 1 := by
  refine ⟨Nat.one_pos, ?_⟩
  intro k hk
  rw [Nat.divisors_one, Finset.sum_singleton] at hk
  rw [Nat.divisors_one]
  rcases Nat.eq_zero_or_pos k with h | h
  · exact ⟨∅, Finset.empty_subset _, by rw [Finset.sum_empty, h]⟩
  · exact ⟨{1}, Finset.Subset.refl _, by rw [Finset.sum_singleton]; omega⟩

theorem p297_practical_two : Practical 2 := by
  have h : Practical (1 * 2) := p297_lemmaQ 1 p297_practical_one 2 (by omega) (by omega)
  rw [Nat.one_mul] at h
  exact h

theorem p297_practical_four : Practical 4 := by
  have h : Practical (2 * 2) := p297_lemmaQ 2 p297_practical_two 2 (by omega) (by omega)
  exact h

theorem p297_practical_six : Practical 6 := by
  have h : Practical (2 * 3) := p297_lemmaQ 2 p297_practical_two 3 (by omega) (by omega)
  exact h

-- The family, in the parameter b (a = b + 1, x = 2 a^2 = 2^(3^k)).
def p297b : ℕ → ℕ
  | 0 => 0
  | (k + 1) => 2 * p297b k ^ 3 + 6 * p297b k ^ 2 + 6 * p297b k + 1

-- x^2 - 1
def p297W (b : ℕ) : ℕ := (2 * b ^ 2 + 4 * b + 1) * (2 * b ^ 2 + 4 * b + 3)

-- 2 x
def p297B (b : ℕ) : ℕ := 4 * (b + 1) ^ 2

-- x^2 + 1
def p297V (b : ℕ) : ℕ := (2 * (b + 1) ^ 2) ^ 2 + 1

theorem p297_stepW (g b : ℕ) (hg : 4 ≤ g) (h : Practical (g * p297W b)) :
    Practical (g * p297W (2 * b ^ 3 + 6 * b ^ 2 + 6 * b + 1)) := by
  obtain ⟨W, hW⟩ : ∃ W, W = p297W b := ⟨_, rfl⟩
  obtain ⟨f1, hf1⟩ : ∃ f1, f1 = (2 * (b + 1) ^ 2) ^ 2 + 2 * (b + 1) ^ 2 + 1 := ⟨_, rfl⟩
  obtain ⟨f2, hf2⟩ : ∃ f2, f2 = (2 * b ^ 2 + 4 * b + 2) * (2 * b ^ 2 + 4 * b + 1) + 1 :=
    ⟨_, rfl⟩
  have e : g * p297W (2 * b ^ 3 + 6 * b ^ 2 + 6 * b + 1) = g * W * f1 * f2 := by
    rw [hW, hf1, hf2]
    unfold p297W
    ring
  have a1 : f1 + (12 * b ^ 4 + 48 * b ^ 3 + 70 * b ^ 2 + 44 * b + 5) = 4 * W := by
    rw [hW, hf1]
    unfold p297W
    ring
  have a1' : f1 ≤ 4 * W := by
    rw [← a1]
    exact Nat.le_add_right _ _
  have a2 : f1 = f2 + 2 * (2 * (b + 1) ^ 2) := by
    rw [hf1, hf2]
    ring
  have a2' : f2 ≤ f1 := by
    rw [a2]
    exact Nat.le_add_right _ _
  have a3 : 4 * W ≤ g * W := Nat.mul_le_mul_right W hg
  have a4 : 1 ≤ f1 := by
    rw [hf1]
    exact Nat.le_add_left _ _
  have a5 : 1 ≤ f2 := by
    rw [hf2]
    exact Nat.le_add_left _ _
  rw [← hW] at h
  have s1 : Practical (g * W * f1) := p297_lemmaQ _ h f1 a4 (by omega)
  have a6 : 1 * f1 ≤ g * W * f1 := Nat.mul_le_mul_right f1 (by omega)
  have s2 : Practical (g * W * f1 * f2) := p297_lemmaQ _ s1 f2 a5 (by omega)
  rw [e]
  exact s2

theorem p297_stepV (g b : ℕ) (hg : 4 ≤ g) (h : Practical (g * p297V b)) :
    Practical (g * p297V (2 * b ^ 3 + 6 * b ^ 2 + 6 * b + 1)) := by
  obtain ⟨V, hV⟩ : ∃ V, V = p297V b := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g1, g1 = (2 * (b + 1) ^ 2) ^ 2 + 2 * (b + 1) ^ 2 + 1
      + 2 * (b + 1) * (2 * (b + 1) ^ 2 + 1) := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g2, g2 = b * (4 * (b + 1) ^ 3 + 2 * (b + 1)) + 1 := ⟨_, rfl⟩
  have e : g * p297V (2 * b ^ 3 + 6 * b ^ 2 + 6 * b + 1) = g * V * g1 * g2 := by
    rw [hV, hg1, hg2]
    unfold p297V
    ring
  have a1 : g1 + (12 * b ^ 4 + 44 * b ^ 3 + 58 * b ^ 2 + 30 * b + 7) = 4 * V := by
    rw [hV, hg1]
    unfold p297V
    ring
  have a1' : g1 ≤ 4 * V := by
    rw [← a1]
    exact Nat.le_add_right _ _
  have a2 : g1 = g2 + (8 * (b + 1) ^ 3 + 4 * (b + 1)) := by
    rw [hg1, hg2]
    ring
  have a2' : g2 ≤ g1 := by
    rw [a2]
    exact Nat.le_add_right _ _
  have a3 : 4 * V ≤ g * V := Nat.mul_le_mul_right V hg
  have a5 : 1 ≤ g2 := by
    rw [hg2]
    exact Nat.le_add_left _ _
  have a4 : 1 ≤ g1 := Nat.le_trans a5 a2'
  rw [← hV] at h
  have s1 : Practical (g * V * g1) := p297_lemmaQ _ h g1 a4 (by omega)
  have a6 : 1 * g1 ≤ g * V * g1 := Nat.mul_le_mul_right g1 (by omega)
  have s2 : Practical (g * V * g1 * g2) := p297_lemmaQ _ s1 g2 a5 (by omega)
  rw [e]
  exact s2

theorem p297_stepB (g b : ℕ) (hg : 4 ≤ g) (h : Practical (g * p297B b)) :
    Practical (g * p297B (2 * b ^ 3 + 6 * b ^ 2 + 6 * b + 1)) := by
  obtain ⟨B, hB⟩ : ∃ B, B = p297B b := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = 2 * (b + 1) ^ 2 := ⟨_, rfl⟩
  have e : g * p297B (2 * b ^ 3 + 6 * b ^ 2 + 6 * b + 1) = g * B * x * x := by
    rw [hB, hx]
    unfold p297B
    ring
  have a1 : B = 2 * x := by
    rw [hB, hx]
    unfold p297B
    ring
  have a3 : 4 * B ≤ g * B := Nat.mul_le_mul_right B hg
  have a4 : 1 ≤ x := by
    rw [hx]
    have h0 : 0 < (b + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos b)
    omega
  rw [← hB] at h
  have s1 : Practical (g * B * x) := p297_lemmaQ _ h x a4 (by omega)
  have a6 : 1 * x ≤ g * B * x := Nat.mul_le_mul_right x (by omega)
  have s2 : Practical (g * B * x * x) := p297_lemmaQ _ s1 x a4 (by omega)
  rw [e]
  exact s2

theorem p297_family (g : ℕ) (hgP : Practical g) (hg : 4 ≤ g) (k : ℕ) :
    Practical (g * p297W (p297b k)) ∧ Practical (g * p297B (p297b k)) ∧
      Practical (g * p297V (p297b k)) := by
  induction k with
  | zero =>
    have hb : p297b 0 = 0 := rfl
    have hW : p297W 0 = 3 := by
      unfold p297W
      norm_num
    have hB : p297B 0 = 4 := by
      unfold p297B
      norm_num
    have hV : p297V 0 = 5 := by
      unfold p297V
      norm_num
    rw [hb, hW, hB, hV]
    exact ⟨p297_lemmaQ g hgP 3 (by omega) (by omega), p297_lemmaQ g hgP 4 (by omega) (by omega),
      p297_lemmaQ g hgP 5 (by omega) (by omega)⟩
  | succ k ih =>
    have hb : p297b (k + 1) = 2 * p297b k ^ 3 + 6 * p297b k ^ 2 + 6 * p297b k + 1 := rfl
    rw [hb]
    exact ⟨p297_stepW g _ hg ih.1, p297_stepB g _ hg ih.2.1, p297_stepV g _ hg ih.2.2⟩

theorem p297_pyth (g b : ℕ) :
    (g * p297V b) ^ 2 = (g * p297W b) ^ 2 + (g * p297B b) ^ 2 := by
  unfold p297V p297W p297B
  ring

theorem p297_gcd (g b : ℕ) :
    Nat.gcd (Nat.gcd (g * p297W b) (g * p297B b)) (g * p297V b) = g := by
  rw [Nat.gcd_mul_left, Nat.gcd_mul_left]
  have hV : p297V b = p297W b + 2 := by
    unfold p297V p297W
    ring
  have hodd : p297W b = 2 * (2 * (b ^ 2 + 2 * b) ^ 2 + 4 * (b ^ 2 + 2 * b) + 1) + 1 := by
    unfold p297W
    ring
  have hdW : Nat.gcd (Nat.gcd (p297W b) (p297B b)) (p297V b) ∣ p297W b :=
    (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hdV : Nat.gcd (Nat.gcd (p297W b) (p297B b)) (p297V b) ∣ p297W b + 2 := by
    have h0 := Nat.gcd_dvd_right (Nat.gcd (p297W b) (p297B b)) (p297V b)
    rw [hV] at h0
    rw [hV]
    exact h0
  have hd2 : Nat.gcd (Nat.gcd (p297W b) (p297B b)) (p297V b) ∣ 2 :=
    (Nat.dvd_add_right hdW).mp hdV
  rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with h1 | h2
  · rw [h1, Nat.mul_one]
  · rw [h2, hodd] at hdW
    omega

theorem p297b_lt (k : ℕ) : p297b k < p297b (k + 1) := by
  have hb : p297b (k + 1) = 2 * p297b k ^ 3 + 6 * p297b k ^ 2 + 6 * p297b k + 1 := rfl
  rw [hb]
  have h1 : p297b k ≤ 6 * p297b k := Nat.le_mul_of_pos_left _ (by norm_num)
  have h2 : 6 * p297b k ≤ 2 * p297b k ^ 3 + 6 * p297b k ^ 2 + 6 * p297b k :=
    Nat.le_add_left _ _
  exact Nat.lt_succ_of_le (Nat.le_trans h1 h2)

theorem p297V_strictMono : StrictMono (fun k => p297V (p297b k)) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h := p297b_lt k
  show (2 * (p297b k + 1) ^ 2) ^ 2 + 1 < (2 * (p297b (k + 1) + 1) ^ 2) ^ 2 + 1
  gcongr

end OeisA294112Corrected

open OMA.S_oeis_a294112 OeisA294112Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a294112.main := by
  constructor
  · refine Set.infinite_of_injective_forall_mem (f := fun k => 4 * p297V (p297b k)) ?_ ?_
    · intro i j hij
      have h1 : p297V (p297b i) = p297V (p297b j) :=
        Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 4) hij
      exact p297V_strictMono.injective h1
    · intro k
      obtain ⟨h1, h2, h3⟩ := p297_family 4 p297_practical_four (le_refl 4) k
      exact ⟨h3, 4 * p297W (p297b k), 4 * p297B (p297b k), h1, h2, p297_pyth 4 _, p297_gcd 4 _⟩
  · refine Set.infinite_of_injective_forall_mem
      (f := fun k => (6 * p297W (p297b k), 6 * p297B (p297b k), 6 * p297V (p297b k))) ?_ ?_
    · intro i j hij
      have h0 : 6 * p297V (p297b i) = 6 * p297V (p297b j) :=
        congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) hij
      have h1 : p297V (p297b i) = p297V (p297b j) :=
        Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 6) h0
      exact p297V_strictMono.injective h1
    · intro k
      obtain ⟨h1, h2, h3⟩ := p297_family 6 p297_practical_six (by norm_num) k
      exact ⟨h1, h2, h3, p297_pyth 6 _, p297_gcd 6 _⟩
