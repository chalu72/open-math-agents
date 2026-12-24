import OMAStatements.S_oeis_a083370

import Mathlib

/-!
# The second half of Cloitre's conjecture for every start m ≥ 2: infinitely many primes p with a(2p) = p

The argument is the one given for oeis-a049591 (branch `oeis-a049591-corrected`); only the bridge to the
encoding of this file is new.
Let S(n) = a(1) + ... + a(n) and k(n) = S(n) / a(n) (n ≥ 2; a(n) is a prime dividing S(n)). One step: if every
prime factor of k is ≤ a, then (a, k) ↦ (a, k + 1); otherwise (a, k) ↦ (g, a·c + 1) with g the largest prime
factor of k, k = g·c. These properties are the structure `CloSys`; they are derived from the definitions of
this file in `clo_sys_gen` and `clo_sys`. Here S(n) is `cloS m n = (termAndSum m (n - 1)).2` (`clo_tas_fst`, `clo_tas_snd`).
Invariant I(n): k(n) ≤ Q for every prime Q > a(n). It is preserved by every step and is reached from every
start. Under I a jump happens exactly when k is the next prime, and goes to (k, a + 1); so d = a(n) + k(n) - n
is constant, and a(2q) = q as soon as every prime p < q has p < q + d and every prime r > q has r ≥ q + d.
Prime gaps are unbounded (M! + 2, ..., M! + M are composite), which gives infinitely many such q
(`clo_infinite`).
-/

namespace OeisA083370Corrected
open OMA.S_oeis_a083370

/-! ### The largest prime factor -/

theorem clo_lpf_mem (k : ℕ) (hk : 2 ≤ k) : largestPrimeFactor k ∈ k.primeFactors := by
  have hne : k.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup k.primeFactors hne id
  have hg : largestPrimeFactor k = i := he
  rw [hg]
  exact hi

theorem clo_lpf_prime (k : ℕ) (hk : 2 ≤ k) : (largestPrimeFactor k).Prime :=
  Nat.prime_of_mem_primeFactors (clo_lpf_mem k hk)

theorem clo_lpf_dvd (k : ℕ) (hk : 2 ≤ k) : largestPrimeFactor k ∣ k :=
  Nat.dvd_of_mem_primeFactors (clo_lpf_mem k hk)

theorem clo_le_lpf (k q : ℕ) (hq : q.Prime) (hd : q ∣ k) (hk : k ≠ 0) :
    q ≤ largestPrimeFactor k := by
  have hmem : q ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hd, hk⟩
  exact Finset.le_sup (f := id) hmem

/-! ### The abstract walk: `F n` is the current prime, `K n` the cofactor of the partial sum -/

structure CloSys (F K : ℕ → ℕ) : Prop where
  pr : ∀ n, 2 ≤ n → (F n).Prime
  big : ∀ n, 2 ≤ n → n ≤ F n * K n
  mono : ∀ n, 2 ≤ n → F n ≤ F (n + 1)
  stay : ∀ n, 2 ≤ n → F (n + 1) = F n → K (n + 1) = K n + 1
  jump : ∀ n, 2 ≤ n → F n < F (n + 1) → ∃ c, K n = F (n + 1) * c ∧ K (n + 1) = F n * c + 1
  top : ∀ n, 2 ≤ n → ∀ q : ℕ, q.Prime → q ∣ K n → q ≤ F (n + 1)

/-- the cofactor does not exceed any prime above the current prime -/
def CloInv (F K : ℕ → ℕ) (n : ℕ) : Prop := ∀ Q : ℕ, Q.Prime → F n < Q → K n ≤ Q

/-- the cofactor exceeds every prime below the current prime -/
def CloLow (F K : ℕ → ℕ) (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p < F n → p + 1 ≤ K n

theorem clo_K_pos {F K : ℕ → ℕ} (h : CloSys F K) (n : ℕ) (hn : 2 ≤ n) : 1 ≤ K n := by
  have hb := h.big n hn
  rcases Nat.eq_zero_or_pos (K n) with h0 | h0
  · rw [h0, Nat.mul_zero] at hb
    omega
  · exact h0

theorem clo_jump_reg {F K : ℕ → ℕ} (h : CloSys F K) (n : ℕ) (hn : 2 ≤ n) (hI : CloInv F K n)
    (hj : F n < F (n + 1)) : K n = F (n + 1) ∧ K (n + 1) = F n + 1 := by
  obtain ⟨c, hc1, hc2⟩ := h.jump n hn hj
  have hp := h.pr (n + 1) (by omega)
  have hle : K n ≤ F (n + 1) := hI (F (n + 1)) hp hj
  have hpos := clo_K_pos h n hn
  have hFpos : 0 < F (n + 1) := hp.pos
  have hc : c = 1 := by
    rcases Nat.lt_trichotomy c 1 with hlt | heq | hgt
    · have hc0 : c = 0 := by omega
      rw [hc0, Nat.mul_zero] at hc1
      omega
    · exact heq
    · have hm : F (n + 1) * 2 ≤ F (n + 1) * c := Nat.mul_le_mul_left _ hgt
      omega
  rw [hc, Nat.mul_one] at hc1 hc2
  exact ⟨hc1, hc2⟩

theorem clo_inv_step {F K : ℕ → ℕ} (h : CloSys F K) (n : ℕ) (hn : 2 ≤ n) (hI : CloInv F K n) :
    CloInv F K (n + 1) := by
  intro Q hQ hlt
  rcases Nat.lt_or_ge (F n) (F (n + 1)) with hj | hs
  · obtain ⟨_, h2⟩ := clo_jump_reg h n hn hI hj
    omega
  · have he : F (n + 1) = F n := Nat.le_antisymm hs (h.mono n hn)
    have hk := h.stay n hn he
    have h1 : K n ≤ Q := hI Q hQ (by omega)
    have h2 : K n ≠ Q := by
      intro heq
      have h3 := h.top n hn Q hQ (Dvd.intro 1 (by omega))
      omega
    omega

theorem clo_inv_all {F K : ℕ → ℕ} (h : CloSys F K) (n₁ : ℕ) (hn : 2 ≤ n₁) (hI : CloInv F K n₁) :
    ∀ n, n₁ ≤ n → CloInv F K n := by
  intro n hn'
  induction n, hn' using Nat.le_induction with
  | base => exact hI
  | succ n hmn ih => exact clo_inv_step h n (by omega) ih

theorem clo_reg_step {F K : ℕ → ℕ} (h : CloSys F K) (n : ℕ) (hn : 2 ≤ n) (hI : CloInv F K n) :
    F (n + 1) + K (n + 1) = F n + K n + 1 := by
  rcases Nat.lt_or_ge (F n) (F (n + 1)) with hj | hs
  · obtain ⟨h1, h2⟩ := clo_jump_reg h n hn hI hj
    omega
  · have he : F (n + 1) = F n := Nat.le_antisymm hs (h.mono n hn)
    have hk := h.stay n hn he
    omega

theorem clo_low_jump {F K : ℕ → ℕ} (h : CloSys F K) (n : ℕ) (hn : 2 ≤ n) (hI : CloInv F K n)
    (hj : F n < F (n + 1)) : CloLow F K (n + 1) := by
  intro p hp hlt
  obtain ⟨h1, h2⟩ := clo_jump_reg h n hn hI hj
  rcases Nat.lt_or_ge (F n) p with hgt | hle
  · have h3 := hI p hp hgt
    omega
  · omega

theorem clo_low_step {F K : ℕ → ℕ} (h : CloSys F K) (n : ℕ) (hn : 2 ≤ n) (hI : CloInv F K n)
    (hL : CloLow F K n) : CloLow F K (n + 1) := by
  rcases Nat.lt_or_ge (F n) (F (n + 1)) with hj | hs
  · exact clo_low_jump h n hn hI hj
  · intro p hp hlt
    have he : F (n + 1) = F n := Nat.le_antisymm hs (h.mono n hn)
    have hk := h.stay n hn he
    have h3 := hL p hp (by omega)
    omega

/-- the cofactor eventually drops below the next prime -/
theorem clo_exists_inv {F K : ℕ → ℕ} (h : CloSys F K) : ∃ n, 2 ≤ n ∧ CloInv F K n := by
  classical
  by_contra hcon
  have hno : ∀ n, 2 ≤ n → ∃ Q : ℕ, Q.Prime ∧ F n < Q ∧ Q < K n := by
    intro n hn
    by_contra hc
    apply hcon
    refine ⟨n, hn, ?_⟩
    intro Q hQ hlt
    by_contra hk
    exact hc ⟨Q, hQ, hlt, by omega⟩
  have hstep : ∀ n, 2 ≤ n → K (n + 1) ≤ K n + 1 := by
    intro n hn
    rcases Nat.lt_or_ge (F n) (F (n + 1)) with hj | hs
    · obtain ⟨c, hc1, hc2⟩ := h.jump n hn hj
      have hm : F n * c ≤ F (n + 1) * c := Nat.mul_le_mul_right c (Nat.le_of_lt hj)
      omega
    · have he : F (n + 1) = F n := Nat.le_antisymm hs (h.mono n hn)
      have hk := h.stay n hn he
      omega
  obtain ⟨R, hRge, hR⟩ := Nat.exists_infinite_primes (K 2 + 1)
  have hex : ∃ T, 2 ≤ T ∧ R ≤ K T := by
    refine ⟨R * R + 2, by omega, ?_⟩
    obtain ⟨Q, hQ, h1, h2⟩ := hno (R * R + 2) (by omega)
    have hb := h.big (R * R + 2) (by omega)
    by_contra hlt
    have hm : F (R * R + 2) * K (R * R + 2) ≤ R * R := Nat.mul_le_mul (by omega) (by omega)
    omega
  obtain ⟨T, hT, hmin⟩ : ∃ T, (2 ≤ T ∧ R ≤ K T) ∧ ∀ m, m < T → ¬ (2 ≤ m ∧ R ≤ K m) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hT3 : 3 ≤ T := by
    rcases Nat.lt_or_ge T 3 with hlt | hge
    · have hT2 : T = 2 := by omega
      rw [hT2] at hT
      omega
    · exact hge
  have hprev : K (T - 1) < R := by
    have hm := hmin (T - 1) (by omega)
    by_contra hc
    exact hm ⟨by omega, by omega⟩
  have hs := hstep (T - 1) (by omega)
  have hTT : T - 1 + 1 = T := by omega
  rw [hTT] at hs
  have hKT : K T = R := by omega
  obtain ⟨Q, hQ, h1, h2⟩ := hno T hT.1
  have hRle : R ≤ F (T + 1) := h.top T hT.1 R hR (Dvd.intro 1 (by omega))
  have hj : F T < F (T + 1) := by omega
  obtain ⟨c, hc1, hc2⟩ := h.jump T hT.1 hj
  have hc : c ≤ 1 := by
    by_contra hc
    have hm : F (T + 1) * 2 ≤ F (T + 1) * c := Nat.mul_le_mul_left _ (by omega)
    omega
  have hc3 : F T * c ≤ F T * 1 := Nat.mul_le_mul_left _ hc
  apply hcon
  refine ⟨T + 1, by omega, ?_⟩
  intro Q' hQ' hlt
  omega

/-- inside the regime the prime changes again -/
theorem clo_exists_jump {F K : ℕ → ℕ} (h : CloSys F K) (n₁ : ℕ) (hn : 2 ≤ n₁)
    (hI : CloInv F K n₁) : ∃ n, n₁ ≤ n ∧ F n < F (n + 1) := by
  by_contra hcon
  have hst : ∀ j, F (n₁ + j) = F n₁ ∧ K (n₁ + j) = K n₁ + j := by
    intro j
    induction j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j ih =>
      obtain ⟨i1, i2⟩ := ih
      have hnj : ¬ F (n₁ + j) < F (n₁ + j + 1) := fun hlt => hcon ⟨n₁ + j, by omega, hlt⟩
      have he : F (n₁ + j + 1) = F (n₁ + j) :=
        Nat.le_antisymm (by omega) (h.mono (n₁ + j) (by omega))
      have hk := h.stay (n₁ + j) (by omega) he
      refine ⟨?_, ?_⟩
      · show F (n₁ + j + 1) = F n₁
        omega
      · show K (n₁ + j + 1) = K n₁ + (j + 1)
        omega
  obtain ⟨Q, hQge, hQ⟩ := Nat.exists_infinite_primes (F n₁ + 1)
  obtain ⟨i1, i2⟩ := hst Q
  have h3 := clo_inv_all h n₁ hn hI (n₁ + Q) (by omega) Q hQ (by omega)
  have h4 := clo_K_pos h n₁ hn
  omega

theorem clo_exists_good {F K : ℕ → ℕ} (h : CloSys F K) :
    ∃ n₂, 2 ≤ n₂ ∧ CloInv F K n₂ ∧ CloLow F K n₂ := by
  obtain ⟨n₁, hn₁, hI⟩ := clo_exists_inv h
  obtain ⟨n, hn, hj⟩ := clo_exists_jump h n₁ hn₁ hI
  have hIn := clo_inv_all h n₁ hn₁ hI n hn
  exact ⟨n + 1, by omega, clo_inv_step h n (by omega) hIn, clo_low_jump h n (by omega) hIn hj⟩

theorem clo_good_all {F K : ℕ → ℕ} (h : CloSys F K) (n₂ : ℕ) (hn : 2 ≤ n₂)
    (hI : CloInv F K n₂) (hL : CloLow F K n₂) :
    ∀ n, n₂ ≤ n → CloInv F K n ∧ CloLow F K n ∧ F n + K n + n₂ = n + (F n₂ + K n₂) := by
  intro n hn'
  induction n, hn' using Nat.le_induction with
  | base => exact ⟨hI, hL, by omega⟩
  | succ n hmn ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have h1 := clo_reg_step h n (by omega) i1
    exact ⟨clo_inv_step h n (by omega) i1, clo_low_step h n (by omega) i1 i2, by omega⟩

/-- the criterion for `F (2 * q) = q` in the regime -/
theorem clo_crit {F K : ℕ → ℕ} (h : CloSys F K) (n₂ : ℕ) (hn : 2 ≤ n₂)
    (hI : CloInv F K n₂) (hL : CloLow F K n₂) (q : ℕ) (hq : q.Prime) (hq2 : n₂ ≤ 2 * q)
    (h1 : ∀ p : ℕ, p.Prime → p < q → p + n₂ < q + (F n₂ + K n₂))
    (h2 : ∀ r : ℕ, r.Prime → q < r → q + (F n₂ + K n₂) ≤ r + n₂) : F (2 * q) = q := by
  obtain ⟨i1, i2, i3⟩ := clo_good_all h n₂ hn hI hL (2 * q) hq2
  have hp := h.pr (2 * q) (by omega)
  rcases Nat.lt_trichotomy (F (2 * q)) q with hlt | heq | hgt
  · have a := i1 q hq hlt
    have b := h1 _ hp hlt
    omega
  · exact heq
  · have a := i2 q hq hgt
    have b := h2 _ hp hgt
    omega

/-! ### Long prime gaps -/

theorem clo_comp (M j : ℕ) (h2 : 2 ≤ j) (hj : j ≤ M) : ¬ (M.factorial + j).Prime := by
  intro hp
  have hd : j ∣ M.factorial + j :=
    Nat.dvd_add (Nat.dvd_factorial (by omega) hj) (Nat.dvd_refl j)
  have hpos := Nat.factorial_pos M
  rcases hp.eq_one_or_self_of_dvd j hd with h1 | h1
  · omega
  · omega

theorem clo_gap_up (m B : ℕ) :
    ∃ q : ℕ, q.Prime ∧ B < q ∧ ∀ p : ℕ, p.Prime → p < q → p + m ≤ q := by
  classical
  have hex : ∃ x, (m + B).factorial + 2 ≤ x ∧ x.Prime := Nat.exists_infinite_primes _
  obtain ⟨q, ⟨hq1, hq2⟩, hmin⟩ : ∃ q, ((m + B).factorial + 2 ≤ q ∧ q.Prime) ∧
      ∀ x, x < q → ¬ ((m + B).factorial + 2 ≤ x ∧ x.Prime) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun x hx => Nat.find_min hex hx⟩
  have hfp := Nat.factorial_pos (m + B)
  have hbig : (m + B).factorial + (m + B) < q := by
    by_contra hc
    have he : (m + B).factorial + (q - (m + B).factorial) = q := by omega
    have hnp := clo_comp (m + B) (q - (m + B).factorial) (by omega) (by omega)
    rw [he] at hnp
    exact hnp hq2
  refine ⟨q, hq2, by omega, ?_⟩
  intro p hp hlt
  have hm := hmin p hlt
  have hp2 : p < (m + B).factorial + 2 := by
    by_contra hc
    exact hm ⟨by omega, hp⟩
  omega

theorem clo_gap_down (m B : ℕ) :
    ∃ q : ℕ, q.Prime ∧ B < q ∧ ∀ r : ℕ, r.Prime → q < r → q + m ≤ r := by
  obtain ⟨P, hPge, hP⟩ := Nat.exists_infinite_primes (B + 1)
  have hfp := Nat.factorial_pos (m + P)
  have hPle : P ≤ (m + P).factorial + 1 := by
    have hsl := Nat.self_le_factorial (m + P)
    omega
  have hq : (Nat.findGreatest Nat.Prime ((m + P).factorial + 1)).Prime :=
    Nat.findGreatest_spec hPle hP
  have hqP : P ≤ Nat.findGreatest Nat.Prime ((m + P).factorial + 1) :=
    Nat.le_findGreatest hPle hP
  have hqle : Nat.findGreatest Nat.Prime ((m + P).factorial + 1) ≤ (m + P).factorial + 1 :=
    Nat.findGreatest_le _
  refine ⟨_, hq, by omega, ?_⟩
  intro r hr hlt
  have h1 : (m + P).factorial + 1 < r := by
    by_contra hc
    exact Nat.findGreatest_is_greatest hlt (by omega) hr
  have h2 : (m + P).factorial + (m + P) < r := by
    by_contra hc
    have he : (m + P).factorial + (r - (m + P).factorial) = r := by omega
    have hnp := clo_comp (m + P) (r - (m + P).factorial) (by omega) (by omega)
    rw [he] at hnp
    exact hnp hr
  omega

/-- the second conjunct for the abstract walk -/
theorem clo_infinite {F K : ℕ → ℕ} (h : CloSys F K) :
    {p : ℕ | p.Prime ∧ F (2 * p) = p}.Infinite := by
  obtain ⟨n₂, hn, hI, hL⟩ := clo_exists_good h
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  rcases Nat.lt_or_ge n₂ (F n₂ + K n₂) with hd | hd
  · obtain ⟨q, hq, hBq, hgap⟩ := clo_gap_down (F n₂ + K n₂) (B + n₂)
    have hmem : q ∈ {p : ℕ | p.Prime ∧ F (2 * p) = p} := by
      refine ⟨hq, clo_crit h n₂ hn hI hL q hq (by omega) ?_ ?_⟩
      · intro p hp hlt
        omega
      · intro r hr hlt
        have h3 := hgap r hr hlt
        omega
    have h4 := hB hmem
    omega
  · obtain ⟨q, hq, hBq, hgap⟩ := clo_gap_up (n₂ + 1) (B + n₂)
    have hmem : q ∈ {p : ℕ | p.Prime ∧ F (2 * p) = p} := by
      refine ⟨hq, clo_crit h n₂ hn hI hL q hq (by omega) ?_ ?_⟩
      · intro p hp hlt
        have h3 := hgap p hp hlt
        omega
      · intro r hr hlt
        omega
    have h4 := hB hmem
    omega

/-! ### A sequence driven by a largest-prime-factor function is such a walk -/

theorem clo_sys_gen (g F S : ℕ → ℕ)
    (hgp : ∀ k, 2 ≤ k → (g k).Prime)
    (hgd : ∀ k, 2 ≤ k → g k ∣ k)
    (hgm : ∀ k q : ℕ, q.Prime → q ∣ k → k ≠ 0 → q ≤ g k)
    (hS1 : 2 ≤ S 1)
    (hF : ∀ n, 1 ≤ n → F (n + 1) = g (S n))
    (hS : ∀ n, 1 ≤ n → S (n + 1) = S n + F (n + 1)) :
    CloSys F (fun n => S n / F n) := by
  have hSge : ∀ n, 1 ≤ n → n + 1 ≤ S n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => omega
    | succ n hmn ih =>
      rw [hS n hmn, hF n hmn]
      have h2 := (hgp (S n) (by omega)).two_le
      omega
  have hS2 : ∀ n, 1 ≤ n → 2 ≤ S n := by
    intro n hn
    have h1 := hSge n hn
    omega
  have hpr : ∀ n, 2 ≤ n → (F n).Prime := by
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rw [hF j (by omega)]
    exact hgp _ (hS2 j (by omega))
  have hdvd : ∀ n, 2 ≤ n → F n ∣ S n := by
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have h1 : F (j + 1) ∣ S j := by
      rw [hF j (by omega)]
      exact hgd _ (hS2 j (by omega))
    rw [hS j (by omega)]
    exact Nat.dvd_add h1 (Nat.dvd_refl _)
  have hfac : ∀ n, 2 ≤ n → S n = F n * (S n / F n) := by
    intro n hn
    exact (Nat.mul_div_cancel' (hdvd n hn)).symm
  have hnext : ∀ n, 2 ≤ n → F (n + 1) = g (S n) := fun n hn => hF n (by omega)
  have hSne : ∀ n, 2 ≤ n → S n ≠ 0 := by
    intro n hn
    have h1 := hS2 n (by omega)
    omega
  refine ⟨hpr, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    show n ≤ F n * (S n / F n)
    rw [← hfac n hn]
    have h1 := hSge n (by omega)
    omega
  · intro n hn
    rw [hnext n hn]
    exact hgm _ _ (hpr n hn) (hdvd n hn) (hSne n hn)
  · intro n hn he
    have hpos := (hpr n hn).pos
    show S (n + 1) / F (n + 1) = S n / F n + 1
    rw [hS n (by omega), he]
    exact Nat.add_div_right _ hpos
  · intro n hn hj
    have hg := hpr (n + 1) (by omega)
    have hgd2 : F (n + 1) ∣ F n * (S n / F n) := by
      rw [← hfac n hn, hnext n hn]
      exact hgd _ (hS2 n (by omega))
    have hgk : F (n + 1) ∣ S n / F n := by
      rcases (Nat.Prime.dvd_mul hg).mp hgd2 with h1 | h1
      · have h3 := Nat.le_of_dvd (hpr n hn).pos h1
        omega
      · exact h1
    obtain ⟨c, hc⟩ := hgk
    refine ⟨c, hc, ?_⟩
    have hS3 : S (n + 1) = F (n + 1) * (F n * c + 1) := by
      rw [hS n (by omega), hfac n hn, hc]
      ring
    show S (n + 1) / F (n + 1) = F n * c + 1
    rw [hS3]
    exact Nat.mul_div_cancel_left _ hg.pos
  · intro n hn q hq hd
    have hd2 : q ∣ S n / F n := hd
    rw [hnext n hn]
    refine hgm _ _ hq ?_ (hSne n hn)
    rw [hfac n hn]
    exact Nat.dvd_trans hd2 (Nat.dvd_mul_left _ _)

/-! ### The sequence of the statement is such a walk -/

/-- the running sum `f m 1 + ... + f m n` (for `n ≥ 1`) -/
def cloS (m n : ℕ) : ℕ := (termAndSum m (n - 1)).2

theorem clo_f_succ (m n : ℕ) : f m (n + 1) = (termAndSum m n).1 := by
  rfl

theorem clo_S_shift (m n : ℕ) : cloS m (n + 1) = (termAndSum m n).2 := by
  rfl

theorem clo_tas_zero (m : ℕ) : termAndSum m 0 = (m, m) := by
  rfl

theorem clo_tas_succ (m n : ℕ) :
    termAndSum m (n + 1) = (largestPrimeFactor (termAndSum m n).2,
      (termAndSum m n).2 + largestPrimeFactor (termAndSum m n).2) := by
  rfl

theorem clo_tas_fst (m n : ℕ) :
    (termAndSum m (n + 1)).1 = largestPrimeFactor (termAndSum m n).2 := by
  rfl

theorem clo_tas_snd (m n : ℕ) :
    (termAndSum m (n + 1)).2 = (termAndSum m n).2 + (termAndSum m (n + 1)).1 := by
  rfl

theorem clo_S_one (m : ℕ) : cloS m 1 = m := by
  have h1 : cloS m (0 + 1) = (termAndSum m 0).2 := clo_S_shift m 0
  have h2 : termAndSum m 0 = (m, m) := clo_tas_zero m
  rw [h2] at h1
  exact h1

theorem clo_sys (m : ℕ) (hm : 2 ≤ m) : CloSys (f m) (fun n => cloS m n / f m n) := by
  refine clo_sys_gen largestPrimeFactor (f m) (cloS m) clo_lpf_prime clo_lpf_dvd clo_le_lpf
    ?_ ?_ ?_
  · have h1 := clo_S_one m
    omega
  · intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have a1 : f m (j + 1 + 1) = (termAndSum m (j + 1)).1 := clo_f_succ m (j + 1)
    have a2 : cloS m (j + 1) = (termAndSum m j).2 := clo_S_shift m j
    have a3 : (termAndSum m (j + 1)).1 = largestPrimeFactor (termAndSum m j).2 :=
      clo_tas_fst m j
    exact a1.trans (a3.trans (congrArg largestPrimeFactor a2.symm))
  · intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have a1 : cloS m (j + 1 + 1) = (termAndSum m (j + 1)).2 := clo_S_shift m (j + 1)
    have a2 : cloS m (j + 1) = (termAndSum m j).2 := clo_S_shift m j
    have a3 : f m (j + 1 + 1) = (termAndSum m (j + 1)).1 := clo_f_succ m (j + 1)
    have a4 : (termAndSum m (j + 1)).2 = (termAndSum m j).2 + (termAndSum m (j + 1)).1 :=
      clo_tas_snd m j
    omega

end OeisA083370Corrected

open OMA.S_oeis_a083370 OeisA083370Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a083370.main := by
  intro m hm
  exact clo_infinite (clo_sys m hm)
