import OMAStatements.S_mo_87328

import Mathlib

/-!
# The bialgebra identity for Littlewood-Richardson coefficients

No result is used as a black box. A semistandard filling of a skew shape with entries < M is encoded as a
pattern P : ℕ → ℕ → ℕ (P j i = end of the entries < j in row i) with consecutive rows interlacing; S(ν, μ; u), the
sum over patterns of the monomials of their weights, is the skew Schur polynomial.
1. Bender-Knuth: a coordinatewise reflection of one row of a pattern swaps two consecutive weights, so S is
   symmetric.
2. Stembridge's theorem (J. Stembridge, A concise proof of the Littlewood-Richardson rule, Electron. J. Combin.
   9 (2002), N5; here in a row-reading variant for patterns, proved from scratch):
   a_{λ+ρ}(u)·S(ν, μ; u) = Σ over λ-Yamanouchi patterns of a_{λ+ρ+wt P}(u), alternants as determinants; the
   violating patterns cancel by a sign-reversing involution.
3. With ν = 0, λ = 0: the bialternant formula; hence S(0, λ)·S(ν, μ) = Σ over λ-Yamanouchi P of S(0, λ + wt P),
   and the S(0, μ) are linearly independent.
4. Bridge: an explicit equivalence between `LR a b c` and the 0-Yamanouchi patterns of shape c/a and weight b;
   a transposition bijection of patterns (companion tableau) shows that the product rule carries the same
   numbers.
5. Splitting a pattern in two alphabets: S(0, r; x, y) = Σ_t S(0, t; x)·S(t, r; y). Expanding
   S(0, k; x, y)·S(0, l; x, y) in two ways and comparing the coefficients of S(0, m; x)·S(0, n; y) gives the
   identity of cardinalities.
6. Both sigma types are finite with these cardinalities, hence equivalent. The bijection is not explicit.
-/

namespace Mo87328Corrected
open OMA.S_mo_87328

/-! ## M1: interlacing vectors and the toggle -/

/-- `a` interlaces `b` (the skew shape `b/a` is a horizontal strip). -/
def p350_il (a b : ℕ → ℕ) : Prop := ∀ i, a i ≤ b i ∧ b (i+1) ≤ a i

/-- prefix sum -/
def p350_ps (n : ℕ) (p : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range n, p i

theorem p350_ps_zero (p : ℕ → ℕ) : p350_ps 0 p = 0 := Finset.sum_range_zero _

theorem p350_ps_succ (n : ℕ) (p : ℕ → ℕ) : p350_ps (n+1) p = p350_ps n p + p n :=
  Finset.sum_range_succ _ _

theorem p350_ps_congr (n : ℕ) (p q : ℕ → ℕ) (h : ∀ i, i < n → p i = q i) :
    p350_ps n p = p350_ps n q :=
  Finset.sum_congr rfl (fun i hi => h i (Finset.mem_range.mp hi))

theorem p350_ps_le (n : ℕ) (p q : ℕ → ℕ) (h : ∀ i, p i ≤ q i) : p350_ps n p ≤ p350_ps n q :=
  Finset.sum_le_sum (fun i _ => h i)

theorem p350_ps_mono (p : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) : p350_ps m p ≤ p350_ps n p := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [p350_ps_succ]; omega

theorem p350_ps_zero_beyond (L : ℕ) (p : ℕ → ℕ) (hp : ∀ i, L ≤ i → p i = 0) (n : ℕ) (h : L ≤ n) :
    p350_ps n p = p350_ps L p := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [p350_ps_succ, ih, hp n hn, Nat.add_zero]

/-- the toggle: reflection of the coordinates `i ≥ r` of `b` inside their interlacing intervals
(coordinate `r` inside the interval capped by `cap`). -/
def p350_tg (a b g : ℕ → ℕ) (r cap : ℕ) : ℕ → ℕ := fun i =>
  if i < r then b i else if i = r then cap + max (a i) (g (i+1)) - b i
  else min (a (i-1)) (g i) + max (a i) (g (i+1)) - b i

theorem p350_tg_lt (a b g : ℕ → ℕ) (r cap : ℕ) {i : ℕ} (h : i < r) :
    p350_tg a b g r cap i = b i := if_pos h

theorem p350_tg_eq (a b g : ℕ → ℕ) (r cap : ℕ) :
    p350_tg a b g r cap r = cap + max (a r) (g (r+1)) - b r := by
  unfold p350_tg; rw [if_neg (lt_irrefl r), if_pos rfl]

theorem p350_tg_gt (a b g : ℕ → ℕ) (r cap : ℕ) {i : ℕ} (h : r < i) :
    p350_tg a b g r cap (i+1-1+0) = p350_tg a b g r cap i ∧
    p350_tg a b g r cap i = min (a (i-1)) (g i) + max (a i) (g (i+1)) - b i := by
  refine ⟨rfl, ?_⟩
  unfold p350_tg; rw [if_neg (by omega), if_neg (by omega)]

theorem p350_tg_succ (a b g : ℕ → ℕ) (r cap : ℕ) {k : ℕ} (h : r ≤ k) :
    p350_tg a b g r cap (k+1) = min (a k) (g (k+1)) + max (a (k+1)) (g (k+1+1)) - b (k+1) := by
  rw [(p350_tg_gt a b g r cap (show r < k+1 by omega)).2, Nat.add_sub_cancel]

/-- (T-a), coordinatewise: the toggled vector lies in the interlacing intervals. -/
theorem p350_tg_bounds (a b g : ℕ → ℕ) (r cap : ℕ) (hab : p350_il a b) (hbg : p350_il b g)
    (h1 : b r ≤ cap) (h2 : cap ≤ g r) (h3 : ∀ k, k + 1 = r → cap ≤ a k) (i : ℕ) :
    a i ≤ p350_tg a b g r cap i ∧ g (i+1) ≤ p350_tg a b g r cap i ∧
      p350_tg a b g r cap i ≤ g i ∧ (∀ k, k + 1 = i → p350_tg a b g r cap i ≤ a k) ∧
      (i = r → p350_tg a b g r cap i ≤ cap) := by
  rcases lt_trichotomy i r with h | h | h
  · rw [p350_tg_lt a b g r cap h]
    exact ⟨(hab i).1, (hbg i).2, (hbg i).1, fun k hk => by subst hk; exact (hab k).2,
      fun hh => by omega⟩
  · subst h
    rw [p350_tg_eq]
    have h4 := hab i
    have h5 := hbg i
    refine ⟨by omega, by omega, by omega, fun k hk => ?_, fun _ => by omega⟩
    have h6 := h3 k hk
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [p350_tg_succ a b g r cap (show r ≤ k by omega)]
    have h4 := hab k
    have h5 := hab (k+1)
    have h6 := hbg (k+1)
    refine ⟨by omega, by omega, by omega, fun k' hk' => ?_, fun hh => by omega⟩
    obtain rfl : k' = k := by omega
    omega

theorem p350_tg_il (a b g : ℕ → ℕ) (r cap : ℕ) (hab : p350_il a b) (hbg : p350_il b g)
    (h1 : b r ≤ cap) (h2 : cap ≤ g r) (h3 : ∀ k, k + 1 = r → cap ≤ a k) :
    p350_il a (p350_tg a b g r cap) ∧ p350_il (p350_tg a b g r cap) g := by
  have hb := p350_tg_bounds a b g r cap hab hbg h1 h2 h3
  exact ⟨fun i => ⟨(hb i).1, (hb (i+1)).2.2.2.1 i rfl⟩, fun i => ⟨(hb i).2.2.1, (hb i).2.1⟩⟩

/-- (T-b): the toggle is an involution. -/
theorem p350_tg_tg (a b g : ℕ → ℕ) (r cap : ℕ) (hab : p350_il a b) (hbg : p350_il b g)
    (h1 : b r ≤ cap) :
    p350_tg a (p350_tg a b g r cap) g r cap = b := by
  funext i
  rcases lt_trichotomy i r with h | h | h
  · rw [p350_tg_lt _ _ _ r cap h, p350_tg_lt _ _ _ r cap h]
  · subst h
    rw [p350_tg_eq, p350_tg_eq]
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [p350_tg_succ _ _ _ r cap (show r ≤ k by omega), p350_tg_succ _ _ _ r cap (show r ≤ k by omega)]
    have h4 := hab k
    have h5 := hab (k+1)
    have h6 := hbg (k+1)
    omega

/-- (T-c), partial sums: telescoping. -/
theorem p350_tg_sum_aux (a b g : ℕ → ℕ) (r cap : ℕ) (hab : p350_il a b) (hbg : p350_il b g)
    (h1 : b r ≤ cap) (k : ℕ) (hk : r ≤ k) :
    p350_ps (k+1) (p350_tg a b g r cap) + p350_ps (k+1) b + p350_ps r a + p350_ps (r+1) g
        + min (a k) (g (k+1))
      = 2 * p350_ps r b + cap + p350_ps (k+1) a + p350_ps (k+1+1) g := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [p350_ps_succ r (p350_tg a b g r cap), p350_ps_succ r b, p350_ps_succ r a,
      p350_ps_succ (r+1) g, p350_tg_eq,
      p350_ps_congr r (p350_tg a b g r cap) b (fun i hi => p350_tg_lt a b g r cap hi)]
    omega
  | succ k hk ih =>
    rw [p350_ps_succ (k+1) (p350_tg a b g r cap), p350_ps_succ (k+1) b, p350_ps_succ (k+1) a,
      p350_ps_succ (k+1+1) g, p350_tg_succ a b g r cap hk]
    have h4 := hab k
    have h5 := hab (k+1)
    have h6 := hbg (k+1)
    omega

/-- (T-c): sizes. -/
theorem p350_tg_sum (a b g : ℕ → ℕ) (r cap L : ℕ) (hab : p350_il a b) (hbg : p350_il b g)
    (h1 : b r ≤ cap) (hg : ∀ i, L ≤ i → g i = 0) (hr : r < L) :
    p350_ps L (p350_tg a b g r cap) + p350_ps L b + p350_ps r a + p350_ps (r+1) g
      = 2 * p350_ps r b + cap + p350_ps L a + p350_ps L g := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  have h := p350_tg_sum_aux a b g r cap hab hbg h1 k (by omega)
  rw [p350_ps_succ (k+1) g, hg (k+1) le_rfl] at h
  omega

/-! ## M2: patterns -/

/-- `P` is a pattern from `nu` to `mu` with `M` steps (a semistandard tableau of shape `mu/nu` with
entries `< M`: the entries `j` of row `i` occupy the columns `[P j i, P (j+1) i)`); `mu` has at most `L` rows. -/
structure p350_IsPat (nu mu : ℕ → ℕ) (M L : ℕ) (P : ℕ → ℕ → ℕ) : Prop where
  h0 : P 0 = nu
  hM : ∀ j, M ≤ j → P j = mu
  hil : ∀ j, p350_il (P j) (P (j+1))
  hL : ∀ i, L ≤ i → mu i = 0

abbrev p350_Pat (nu mu : ℕ → ℕ) (M L : ℕ) : Type := {P : ℕ → ℕ → ℕ // p350_IsPat nu mu M L P}

theorem p350_pat_le {nu mu : ℕ → ℕ} {M L : ℕ} {P : ℕ → ℕ → ℕ} (h : p350_IsPat nu mu M L P)
    {j j' : ℕ} (hj : j ≤ j') (i : ℕ) : P j i ≤ P j' i := by
  induction j', hj using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (h.hil n i).1

theorem p350_pat_le_mu {nu mu : ℕ → ℕ} {M L : ℕ} {P : ℕ → ℕ → ℕ} (h : p350_IsPat nu mu M L P)
    (j i : ℕ) : P j i ≤ mu i := by
  have h1 := p350_pat_le h (le_max_left j M) i
  rw [h.hM _ (le_max_right j M)] at h1
  exact h1

theorem p350_pat_zero {nu mu : ℕ → ℕ} {M L : ℕ} {P : ℕ → ℕ → ℕ} (h : p350_IsPat nu mu M L P)
    (j i : ℕ) (hi : L ≤ i) : P j i = 0 := by
  have h1 := p350_pat_le_mu h j i
  rw [h.hL i hi] at h1
  omega

theorem p350_pat_ps_le {nu mu : ℕ → ℕ} {M L : ℕ} {P : ℕ → ℕ → ℕ} (h : p350_IsPat nu mu M L P)
    (n : ℕ) {j j' : ℕ} (hj : j ≤ j') : p350_ps n (P j) ≤ p350_ps n (P j') :=
  p350_ps_le n _ _ (fun i => p350_pat_le h hj i)

theorem p350_pat_bound {nu mu : ℕ → ℕ} {M L : ℕ} {P : ℕ → ℕ → ℕ} (h : p350_IsPat nu mu M L P)
    (j i : ℕ) : P j i ≤ p350_ps L mu := by
  by_cases hi : i < L
  · exact (p350_pat_le_mu h j i).trans
      (Finset.single_le_sum (f := mu) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi))
  · rw [p350_pat_zero h j i (by omega)]
    exact Nat.zero_le _

instance p350_pat_finite (nu mu : ℕ → ℕ) (M L : ℕ) : Finite (p350_Pat nu mu M L) := by
  let f : p350_Pat nu mu M L → (Fin (M+1) → Fin L → Fin (p350_ps L mu + 1)) :=
    fun P j i => ⟨P.1 j.1 i.1, Nat.lt_succ_of_le (p350_pat_bound P.2 j.1 i.1)⟩
  refine Finite.of_injective f ?_
  intro P Q hPQ
  apply Subtype.ext
  funext j i
  by_cases hi : i < L
  · by_cases hj : j ≤ M
    · have h1 := congrFun (congrFun hPQ ⟨j, by omega⟩) ⟨i, hi⟩
      exact congrArg Fin.val h1
    · rw [P.2.hM j (by omega), Q.2.hM j (by omega)]
  · rw [p350_pat_zero P.2 j i (by omega), p350_pat_zero Q.2 j i (by omega)]

noncomputable instance p350_pat_fintype (nu mu : ℕ → ℕ) (M L : ℕ) : Fintype (p350_Pat nu mu M L) :=
  Fintype.ofFinite _

/-- weight: number of entries `j` -/
def p350_wt (L : ℕ) (P : ℕ → ℕ → ℕ) (j : ℕ) : ℕ := p350_ps L (P (j+1)) - p350_ps L (P j)

/-- replace row `j+1` -/
def p350_rep (P : ℕ → ℕ → ℕ) (j : ℕ) (b : ℕ → ℕ) : ℕ → ℕ → ℕ := fun x => if x = j + 1 then b else P x

theorem p350_rep_self (P : ℕ → ℕ → ℕ) (j : ℕ) (b : ℕ → ℕ) : p350_rep P j b (j+1) = b := if_pos rfl

theorem p350_rep_ne (P : ℕ → ℕ → ℕ) (j : ℕ) (b : ℕ → ℕ) {x : ℕ} (h : x ≠ j + 1) :
    p350_rep P j b x = P x := if_neg h

theorem p350_rep_isPat {nu mu : ℕ → ℕ} {M L : ℕ} {P : ℕ → ℕ → ℕ} (h : p350_IsPat nu mu M L P)
    (j : ℕ) (hj : j + 1 < M) (b : ℕ → ℕ) (h1 : p350_il (P j) b) (h2 : p350_il b (P (j+1+1))) :
    p350_IsPat nu mu M L (p350_rep P j b) := by
  refine ⟨?_, ?_, ?_, h.hL⟩
  · rw [p350_rep_ne P j b (by omega)]
    exact h.h0
  · intro x hx
    rw [p350_rep_ne P j b (by omega)]
    exact h.hM x hx
  · intro x
    by_cases hx : x = j
    · subst hx
      rw [p350_rep_self, p350_rep_ne P x b (by omega)]
      exact h1
    · by_cases hx2 : x = j + 1
      · subst hx2
        rw [p350_rep_self, p350_rep_ne P j b (by omega)]
        exact h2
      · rw [p350_rep_ne P j b hx2, p350_rep_ne P j b (show x + 1 ≠ j + 1 by omega)]
        exact h.hil x

/-- weights of a pattern with one row replaced -/
theorem p350_rep_wt (L : ℕ) (P : ℕ → ℕ → ℕ) (j : ℕ) (b : ℕ → ℕ) :
    p350_wt L (p350_rep P j b) j = p350_ps L b - p350_ps L (P j) ∧
    p350_wt L (p350_rep P j b) (j+1) = p350_ps L (P (j+1+1)) - p350_ps L b ∧
    ∀ x, x ≠ j → x ≠ j + 1 → p350_wt L (p350_rep P j b) x = p350_wt L P x := by
  refine ⟨?_, ?_, ?_⟩
  · unfold p350_wt
    rw [p350_rep_self, p350_rep_ne P j b (by omega)]
  · unfold p350_wt
    rw [p350_rep_self, p350_rep_ne P j b (by omega)]
  · intro x h1 h2
    unfold p350_wt
    rw [p350_rep_ne P j b (show x + 1 ≠ j + 1 by omega), p350_rep_ne P j b h2]

/-! ### the Bender-Knuth involution -/

def p350_bkrow (P : ℕ → ℕ → ℕ) (j : ℕ) : ℕ → ℕ :=
  p350_tg (P j) (P (j+1)) (P (j+1+1)) 0 (P (j+1+1) 0)

def p350_bk (P : ℕ → ℕ → ℕ) (j : ℕ) : ℕ → ℕ → ℕ := p350_rep P j (p350_bkrow P j)

theorem p350_bk_isPat {nu mu : ℕ → ℕ} {M L : ℕ} {P : ℕ → ℕ → ℕ} (h : p350_IsPat nu mu M L P)
    (j : ℕ) (hj : j + 1 < M) : p350_IsPat nu mu M L (p350_bk P j) := by
  have hil := p350_tg_il (P j) (P (j+1)) (P (j+1+1)) 0 (P (j+1+1) 0) (h.hil j) (h.hil (j+1))
    (h.hil (j+1) 0).1 le_rfl (fun k hk => by omega)
  exact p350_rep_isPat h j hj _ hil.1 hil.2

theorem p350_bk_bk {nu mu : ℕ → ℕ} {M L : ℕ} {P : ℕ → ℕ → ℕ} (h : p350_IsPat nu mu M L P)
    (j : ℕ) : p350_bk (p350_bk P j) j = P := by
  funext x
  by_cases hx : x = j + 1
  · subst hx
    have e1 : p350_bk P j j = P j := p350_rep_ne P j _ (by omega)
    have e2 : p350_bk P j (j+1) = p350_bkrow P j := p350_rep_self P j _
    have e3 : p350_bk P j (j+1+1) = P (j+1+1) := p350_rep_ne P j _ (by omega)
    have e4 : p350_bk (p350_bk P j) j (j+1) = p350_bkrow (p350_bk P j) j := p350_rep_self _ j _
    rw [e4, p350_bkrow, e1, e2, e3, p350_bkrow]
    exact p350_tg_tg _ _ _ 0 _ (h.hil j) (h.hil (j+1)) (h.hil (j+1) 0).1
  · have e1 : p350_bk (p350_bk P j) j x = p350_bk P j x := p350_rep_ne _ j _ hx
    have e2 : p350_bk P j x = P x := p350_rep_ne P j _ hx
    rw [e1, e2]

theorem p350_bk_size {nu mu : ℕ → ℕ} {M L : ℕ} {P : ℕ → ℕ → ℕ} (h : p350_IsPat nu mu M L P)
    (j : ℕ) : p350_ps L (p350_bkrow P j) + p350_ps L (P (j+1)) = p350_ps L (P j) + p350_ps L (P (j+1+1)) := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    simp only [p350_ps_zero]
  · have h1 := p350_tg_sum (P j) (P (j+1)) (P (j+1+1)) 0 (P (j+1+1) 0) L (h.hil j) (h.hil (j+1))
      (h.hil (j+1) 0).1 (fun i hi => p350_pat_zero h _ i hi) hL
    rw [p350_ps_succ 0 (P (j+1+1))] at h1
    simp only [p350_ps_zero] at h1
    unfold p350_bkrow
    omega

/-- (BK): the weights `j`, `j+1` are exchanged. -/
theorem p350_bk_wt {nu mu : ℕ → ℕ} {M L : ℕ} {P : ℕ → ℕ → ℕ} (h : p350_IsPat nu mu M L P)
    (j : ℕ) :
    p350_wt L (p350_bk P j) j = p350_wt L P (j+1) ∧
    p350_wt L (p350_bk P j) (j+1) = p350_wt L P j ∧
    ∀ x, x ≠ j → x ≠ j + 1 → p350_wt L (p350_bk P j) x = p350_wt L P x := by
  have hw := p350_rep_wt L P j (p350_bkrow P j)
  have hs := p350_bk_size h j
  have h1 := p350_pat_ps_le h L (Nat.le_add_right j 1)
  have h2 := p350_pat_ps_le h L (Nat.le_add_right (j+1) 1)
  refine ⟨?_, ?_, hw.2.2⟩
  · have e := hw.1
    unfold p350_bk
    rw [e]
    unfold p350_wt
    omega
  · have e := hw.2.1
    unfold p350_bk
    rw [e]
    unfold p350_wt
    omega

/-! ### Yamanouchi patterns and the sign-reversing involution -/

/-- violation at value `j`, row `r`:
`lam (j+1) + #(entries j+1 in rows ≤ r) > lam j + #(entries j in rows < r)` -/
def p350_V (lam : ℕ → ℕ) (P : ℕ → ℕ → ℕ) (j r : ℕ) : Prop :=
  lam j + p350_ps r (P (j+1)) + p350_ps (r+1) (P (j+1))
    < lam (j+1) + p350_ps (r+1) (P (j+1+1)) + p350_ps r (P j)

def p350_Yam (lam : ℕ → ℕ) (P : ℕ → ℕ → ℕ) : Prop := ∀ j r, ¬ p350_V lam P j r

theorem p350_V_bound {nu mu : ℕ → ℕ} {M L : ℕ} {P : ℕ → ℕ → ℕ} (h : p350_IsPat nu mu M L P)
    {lam : ℕ → ℕ} (hlam : Antitone lam) {j r : ℕ} (hV : p350_V lam P j r) : j + 1 < M := by
  by_contra hj
  have e1 : P (j+1) = mu := h.hM _ (by omega)
  have e2 : P (j+1+1) = mu := h.hM _ (by omega)
  unfold p350_V at hV
  rw [e1, e2] at hV
  have h1 := hlam (Nat.le_add_right j 1)
  have h2 := p350_ps_le r (P j) mu (fun i => p350_pat_le_mu h j i)
  omega

/-- (V2): for a Yamanouchi pattern `lam + wt` is antitone. -/
theorem p350_yam_wt {nu mu : ℕ → ℕ} {M L : ℕ} {P : ℕ → ℕ → ℕ} (h : p350_IsPat nu mu M L P)
    {lam : ℕ → ℕ} (hY : p350_Yam lam P) (j : ℕ) :
    lam (j+1) + p350_wt L P (j+1) ≤ lam j + p350_wt L P j := by
  have hV := hY j L
  unfold p350_V at hV
  rw [p350_ps_succ L (P (j+1)), p350_ps_succ L (P (j+1+1)), p350_pat_zero h (j+1) L le_rfl,
    p350_pat_zero h (j+1+1) L le_rfl] at hV
  have h1 := p350_pat_ps_le h L (Nat.le_add_right j 1)
  have h2 := p350_pat_ps_le h L (Nat.le_add_right (j+1) 1)
  unfold p350_wt
  omega

/-- `(j, r)` is the first violation: `r` minimal, then `j` maximal. -/
def p350_First (lam : ℕ → ℕ) (P : ℕ → ℕ → ℕ) (j r : ℕ) : Prop :=
  p350_V lam P j r ∧ (∀ r', r' < r → ∀ j', ¬ p350_V lam P j' r') ∧ (∀ j', j < j' → ¬ p350_V lam P j' r)

theorem p350_first_exists {nu mu : ℕ → ℕ} {M L : ℕ} {P : ℕ → ℕ → ℕ} (h : p350_IsPat nu mu M L P)
    {lam : ℕ → ℕ} (hlam : Antitone lam) (hbad : ¬ p350_Yam lam P) : ∃ j r, p350_First lam P j r := by
  classical
  have hex : ∃ r, ∃ j, p350_V lam P j r := by
    by_contra hcon
    exact hbad (fun j r hV => hcon ⟨r, j, hV⟩)
  obtain ⟨j0, hj0⟩ := Nat.find_spec hex
  refine ⟨Nat.findGreatest (fun j => p350_V lam P j (Nat.find hex)) M, Nat.find hex, ?_, ?_, ?_⟩
  · have hb := p350_V_bound h hlam hj0
    exact Nat.findGreatest_spec (P := fun j => p350_V lam P j (Nat.find hex)) (show j0 ≤ M by omega) hj0
  · intro r' hr' j' hV
    exact Nat.find_min hex hr' ⟨j', hV⟩
  · intro j' hj' hV
    have hb := p350_V_bound h hlam hV
    exact Nat.findGreatest_is_greatest hj' (show j' ≤ M by omega) hV

theorem p350_first_unique {lam : ℕ → ℕ} {P : ℕ → ℕ → ℕ} {j r j' r' : ℕ}
    (h1 : p350_First lam P j r) (h2 : p350_First lam P j' r') : j = j' ∧ r = r' := by
  have hr : r = r' := by
    rcases lt_trichotomy r r' with h | h | h
    · exact absurd h1.1 (h2.2.1 r h j)
    · exact h
    · exact absurd h2.1 (h1.2.1 r' h j')
  subst hr
  refine ⟨?_, rfl⟩
  rcases lt_trichotomy j j' with h | h | h
  · exact absurd h2.1 (h1.2.2 j' h)
  · exact h
  · exact absurd h1.1 (h2.2.2 j h)

theorem p350_first_lt {nu mu : ℕ → ℕ} {M L : ℕ} {P : ℕ → ℕ → ℕ} (h : p350_IsPat nu mu M L P)
    {lam : ℕ → ℕ} (hlam : Antitone lam) {j r : ℕ} (hF : p350_First lam P j r) : r < L := by
  by_contra hr
  have hV := hF.1
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · subst h0
    unfold p350_V at hV
    rw [p350_ps_succ 0 (P (j+1)), p350_ps_succ 0 (P (j+1+1)), p350_pat_zero h (j+1) 0 (by omega),
      p350_pat_zero h (j+1+1) 0 (by omega)] at hV
    simp only [p350_ps_zero] at hV
    have h1 := hlam (Nat.le_add_right j 1)
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    apply hF.2.1 k (by omega) j
    unfold p350_V at hV ⊢
    rw [p350_ps_succ (k+1) (P (j+1)), p350_ps_succ (k+1) (P (j+1+1)),
      p350_pat_zero h (j+1+1) (k+1) (by omega), p350_ps_succ k (P j), p350_ps_succ k (P (j+1))] at hV
    rw [p350_ps_succ k (P (j+1))]
    have h1 := (h.hil j k).1
    omega

/-- the cap `g_r - t` of the partial toggle -/
def p350_cap (lam : ℕ → ℕ) (P : ℕ → ℕ → ℕ) (j r : ℕ) : ℕ :=
  lam (j+1) + p350_ps (r+1) (P (j+1+1)) + p350_ps r (P j) - (lam j + 2 * p350_ps r (P (j+1))) - 1

def p350_jrow (lam : ℕ → ℕ) (P : ℕ → ℕ → ℕ) (j r : ℕ) : ℕ → ℕ :=
  p350_tg (P j) (P (j+1)) (P (j+1+1)) r (p350_cap lam P j r)

def p350_J1 (lam : ℕ → ℕ) (P : ℕ → ℕ → ℕ) (j r : ℕ) : ℕ → ℕ → ℕ := p350_rep P j (p350_jrow lam P j r)

/-- (J1) -/
theorem p350_cap_bounds {nu mu : ℕ → ℕ} {M L : ℕ} {P : ℕ → ℕ → ℕ} (h : p350_IsPat nu mu M L P)
    {lam : ℕ → ℕ} (hlam : Antitone lam) {j r : ℕ} (hF : p350_First lam P j r) :
    P (j+1) r ≤ p350_cap lam P j r ∧ p350_cap lam P j r ≤ P (j+1+1) r ∧
      ∀ k, k + 1 = r → p350_cap lam P j r ≤ P j k := by
  have hV := hF.1
  unfold p350_V at hV
  rw [p350_ps_succ r (P (j+1)), p350_ps_succ r (P (j+1+1))] at hV
  unfold p350_cap
  rw [p350_ps_succ r (P (j+1+1))]
  refine ⟨by omega, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst h0
      simp only [p350_ps_zero]
      have h1 := hlam (Nat.le_add_right j 1)
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      have hn := hF.2.1 k (by omega) j
      unfold p350_V at hn
      rw [p350_ps_succ k (P (j+1))] at hn
      rw [p350_ps_succ k (P (j+1)), p350_ps_succ k (P j)]
      have h1 := h.hil j k
      omega
  · intro k hk
    subst hk
    have hn := hF.2.1 k (by omega) j
    unfold p350_V at hn
    rw [p350_ps_succ k (P (j+1))] at hn
    rw [p350_ps_succ k (P (j+1)), p350_ps_succ k (P j)]
    have h1 := h.hil j k
    have h2 := h.hil (j+1) k
    omega

theorem p350_J1_isPat {nu mu : ℕ → ℕ} {M L : ℕ} {P : ℕ → ℕ → ℕ} (h : p350_IsPat nu mu M L P)
    {lam : ℕ → ℕ} (hlam : Antitone lam) {j r : ℕ} (hF : p350_First lam P j r) :
    p350_IsPat nu mu M L (p350_J1 lam P j r) := by
  have hb := p350_cap_bounds h hlam hF
  have hil := p350_tg_il (P j) (P (j+1)) (P (j+1+1)) r (p350_cap lam P j r) (h.hil j) (h.hil (j+1))
    hb.1 hb.2.1 hb.2.2
  exact p350_rep_isPat h j (p350_V_bound h hlam hF.1) _ hil.1 hil.2

theorem p350_J1_ne (lam : ℕ → ℕ) (P : ℕ → ℕ → ℕ) (j r : ℕ) {x : ℕ} (hx : x ≠ j + 1) :
    p350_J1 lam P j r x = P x := p350_rep_ne P j _ hx

theorem p350_J1_self (lam : ℕ → ℕ) (P : ℕ → ℕ → ℕ) (j r : ℕ) :
    p350_J1 lam P j r (j+1) = p350_tg (P j) (P (j+1)) (P (j+1+1)) r (p350_cap lam P j r) :=
  p350_rep_self P j _

theorem p350_J1_ps (lam : ℕ → ℕ) (P : ℕ → ℕ → ℕ) (j r x n : ℕ) (hn : n ≤ r) :
    p350_ps n (p350_J1 lam P j r x) = p350_ps n (P x) := by
  by_cases hx : x = j + 1
  · subst hx
    rw [p350_J1_self]
    exact p350_ps_congr n _ _ (fun i hi => p350_tg_lt _ _ _ r _ (by omega))
  · rw [p350_J1_ne lam P j r hx]

theorem p350_J1_V_lt (lam : ℕ → ℕ) (P : ℕ → ℕ → ℕ) (j r j' r' : ℕ) (hr : r' < r) :
    p350_V lam (p350_J1 lam P j r) j' r' ↔ p350_V lam P j' r' := by
  unfold p350_V
  rw [p350_J1_ps lam P j r (j'+1) r' (by omega), p350_J1_ps lam P j r (j'+1) (r'+1) (by omega),
    p350_J1_ps lam P j r (j'+1+1) (r'+1) (by omega), p350_J1_ps lam P j r j' r' (by omega)]

theorem p350_J1_V_gt (lam : ℕ → ℕ) (P : ℕ → ℕ → ℕ) (j r j' : ℕ) (hj : j < j') :
    p350_V lam (p350_J1 lam P j r) j' r ↔ p350_V lam P j' r := by
  unfold p350_V
  rw [p350_J1_ne lam P j r (show j' + 1 ≠ j + 1 by omega),
    p350_J1_ne lam P j r (show j' + 1 + 1 ≠ j + 1 by omega), p350_J1_ps lam P j r j' r le_rfl]

theorem p350_J1_cap (lam : ℕ → ℕ) (P : ℕ → ℕ → ℕ) (j r : ℕ) :
    p350_cap lam (p350_J1 lam P j r) j r = p350_cap lam P j r := by
  unfold p350_cap
  rw [p350_J1_ne lam P j r (show j + 1 + 1 ≠ j + 1 by omega),
    p350_J1_ne lam P j r (show j ≠ j + 1 by omega), p350_J1_ps lam P j r (j+1) r le_rfl]

/-- (J2) the toggled pattern has the same first violation -/
theorem p350_J1_first {nu mu : ℕ → ℕ} {M L : ℕ} {P : ℕ → ℕ → ℕ} (h : p350_IsPat nu mu M L P)
    {lam : ℕ → ℕ} (hlam : Antitone lam) {j r : ℕ} (hF : p350_First lam P j r) :
    p350_First lam (p350_J1 lam P j r) j r := by
  refine ⟨?_, fun r' hr' j' => ?_, fun j' hj' => ?_⟩
  · have hb := p350_cap_bounds h hlam hF
    have htb := (p350_tg_bounds (P j) (P (j+1)) (P (j+1+1)) r (p350_cap lam P j r) (h.hil j)
      (h.hil (j+1)) hb.1 hb.2.1 hb.2.2 r).2.2.2.2 rfl
    have hV := hF.1
    unfold p350_V at hV ⊢
    rw [p350_J1_ne lam P j r (show j + 1 + 1 ≠ j + 1 by omega),
      p350_J1_ne lam P j r (show j ≠ j + 1 by omega),
      p350_ps_succ r (p350_J1 lam P j r (j+1)), p350_J1_ps lam P j r (j+1) r le_rfl, p350_J1_self]
    unfold p350_cap at htb ⊢
    rw [p350_ps_succ r (P (j+1))] at hV
    omega
  · rw [p350_J1_V_lt lam P j r j' r' hr']
    exact hF.2.1 r' hr' j'
  · rw [p350_J1_V_gt lam P j r j' hj']
    exact hF.2.2 j' hj'

/-- (J2) involution -/
theorem p350_J1_J1 {nu mu : ℕ → ℕ} {M L : ℕ} {P : ℕ → ℕ → ℕ} (h : p350_IsPat nu mu M L P)
    {lam : ℕ → ℕ} (hlam : Antitone lam) {j r : ℕ} (hF : p350_First lam P j r) :
    p350_J1 lam (p350_J1 lam P j r) j r = P := by
  have hb := p350_cap_bounds h hlam hF
  funext x
  by_cases hx : x = j + 1
  · subst hx
    rw [p350_J1_self, p350_J1_cap, p350_J1_ne lam P j r (show j ≠ j + 1 by omega),
      p350_J1_ne lam P j r (show j + 1 + 1 ≠ j + 1 by omega), p350_J1_self]
    exact p350_tg_tg _ _ _ r _ (h.hil j) (h.hil (j+1)) hb.1
  · rw [p350_J1_ne _ _ j r hx, p350_J1_ne lam P j r hx]

/-- (J3) the exponents `lam j + (M-1-j) + wt j` at `j`, `j+1` are exchanged -/
theorem p350_J1_wt {nu mu : ℕ → ℕ} {M L : ℕ} {P : ℕ → ℕ → ℕ} (h : p350_IsPat nu mu M L P)
    {lam : ℕ → ℕ} (hlam : Antitone lam) {j r : ℕ} (hF : p350_First lam P j r) :
    lam j + p350_wt L (p350_J1 lam P j r) j + 1 = lam (j+1) + p350_wt L P (j+1) ∧
    lam (j+1) + p350_wt L (p350_J1 lam P j r) (j+1) = lam j + p350_wt L P j + 1 ∧
    ∀ x, x ≠ j → x ≠ j + 1 → p350_wt L (p350_J1 lam P j r) x = p350_wt L P x := by
  have hb := p350_cap_bounds h hlam hF
  have hr := p350_first_lt h hlam hF
  have hw := p350_rep_wt L P j (p350_jrow lam P j r)
  have hs := p350_tg_sum (P j) (P (j+1)) (P (j+1+1)) r (p350_cap lam P j r) L (h.hil j) (h.hil (j+1))
    hb.1 (fun i hi => p350_pat_zero h _ i hi) hr
  have hP' := p350_J1_isPat h hlam hF
  have h1 := p350_pat_ps_le h L (Nat.le_add_right j 1)
  have h2 := p350_pat_ps_le h L (Nat.le_add_right (j+1) 1)
  have h3 := p350_pat_ps_le hP' L (Nat.le_add_right j 1)
  have h4 := p350_pat_ps_le hP' L (Nat.le_add_right (j+1) 1)
  rw [p350_J1_self, p350_J1_ne lam P j r (show j ≠ j + 1 by omega)] at h3
  rw [p350_J1_self, p350_J1_ne lam P j r (show j + 1 + 1 ≠ j + 1 by omega)] at h4
  have hV := hF.1
  unfold p350_V at hV
  rw [p350_ps_succ r (P (j+1))] at hV
  have hc : p350_cap lam P j r + (lam j + 2 * p350_ps r (P (j+1))) + 1
      = lam (j+1) + p350_ps (r+1) (P (j+1+1)) + p350_ps r (P j) := by
    unfold p350_cap
    omega
  refine ⟨?_, ?_, hw.2.2⟩
  · have e := hw.1
    unfold p350_J1
    rw [e]
    unfold p350_wt p350_jrow
    omega
  · have e := hw.2.1
    unfold p350_J1
    rw [e]
    unfold p350_wt p350_jrow
    omega

/-! ## M3: skew Schur polynomials, alternants, Stembridge's theorem -/

/-- skew Schur polynomial as a sum over patterns -/
noncomputable def p350_S {R : Type*} [CommRing R] (nu mu : ℕ → ℕ) (M L : ℕ) (u : Fin M → R) : R :=
  ∑ P : p350_Pat nu mu M L, ∏ j : Fin M, u j ^ p350_wt L P.1 j

/-- alternant -/
def p350_alt {R : Type*} [CommRing R] (M : ℕ) (u : Fin M → R) (e : Fin M → ℕ) : R :=
  Matrix.det (Matrix.of fun (i j : Fin M) => u i ^ e j)

theorem p350_alt_swap {R : Type*} [CommRing R] (M : ℕ) (u : Fin M → R) (e : Fin M → ℕ)
    (a b : Fin M) (hab : a ≠ b) :
    p350_alt M u (e ∘ Equiv.swap a b) = - p350_alt M u e := by
  unfold p350_alt
  have h := Matrix.det_permute' (Equiv.swap a b) (Matrix.of fun (i j : Fin M) => u i ^ e j)
  rw [Equiv.Perm.sign_swap hab] at h
  have e1 : (Matrix.of fun (i j : Fin M) => u i ^ (e ∘ Equiv.swap a b) j)
      = (Matrix.of fun (i j : Fin M) => u i ^ e j).submatrix id (Equiv.swap a b) := by
    ext i j
    rfl
  rw [e1, h]
  simp only [Units.val_neg, Units.val_one, Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_mul, one_mul]

theorem p350_alt_eq_zero {R : Type*} [CommRing R] (M : ℕ) (u : Fin M → R) (e : Fin M → ℕ)
    (a b : Fin M) (hab : a ≠ b) (he : e a = e b) : p350_alt M u e = 0 := by
  unfold p350_alt
  refine Matrix.det_zero_of_column_eq hab (fun k => ?_)
  simp only [Matrix.of_apply, he]

/-- exchange of two adjacent values of a function on `Fin M` -/
theorem p350_swap_fun (M jv : ℕ) (hj : jv + 1 < M) (f g : ℕ → ℕ) (h1 : f jv = g (jv+1))
    (h2 : f (jv+1) = g jv) (h3 : ∀ x, x ≠ jv → x ≠ jv + 1 → f x = g x) :
    (fun x : Fin M => f x) = (fun x : Fin M => g x) ∘
      Equiv.swap (⟨jv, by omega⟩ : Fin M) (⟨jv+1, hj⟩ : Fin M) := by
  funext x
  by_cases hx1 : x = (⟨jv, by omega⟩ : Fin M)
  · subst hx1
    simp only [Function.comp_apply, Equiv.swap_apply_left]
    exact h1
  · by_cases hx2 : x = (⟨jv+1, hj⟩ : Fin M)
    · subst hx2
      simp only [Function.comp_apply, Equiv.swap_apply_right]
      exact h2
    · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
      exact h3 x (fun hh => hx1 (Fin.ext hh)) (fun hh => hx2 (Fin.ext hh))

def p350_bkP {nu mu : ℕ → ℕ} {M L : ℕ} (j : ℕ) (hj : j + 1 < M) (P : p350_Pat nu mu M L) :
    p350_Pat nu mu M L := ⟨p350_bk P.1 j, p350_bk_isPat P.2 j hj⟩

theorem p350_bkP_bkP {nu mu : ℕ → ℕ} {M L : ℕ} (j : ℕ) (hj : j + 1 < M) (P : p350_Pat nu mu M L) :
    p350_bkP j hj (p350_bkP j hj P) = P := Subtype.ext (p350_bk_bk P.2 j)

/-- symmetry under an adjacent transposition -/
theorem p350_S_swap {R : Type*} [CommRing R] (nu mu : ℕ → ℕ) (M L : ℕ) (j : ℕ) (hj : j + 1 < M)
    (u : Fin M → R) :
    p350_S nu mu M L (u ∘ Equiv.swap (⟨j, by omega⟩ : Fin M) (⟨j+1, hj⟩ : Fin M)) = p350_S nu mu M L u := by
  unfold p350_S
  have hinv : Function.Involutive (p350_bkP (nu := nu) (mu := mu) (L := L) j hj) := p350_bkP_bkP j hj
  rw [← Equiv.sum_comp (Function.Involutive.toPerm _ hinv)
    (fun P : p350_Pat nu mu M L => ∏ x : Fin M, u x ^ p350_wt L P.1 x)]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  have hw := p350_bk_wt P.2 j
  have e := p350_swap_fun M j hj (p350_wt L (p350_bk P.1 j)) (p350_wt L P.1) hw.1 hw.2.1 hw.2.2
  simp only [Function.Involutive.coe_toPerm, p350_bkP]
  rw [← Equiv.prod_comp (Equiv.swap (⟨j, by omega⟩ : Fin M) (⟨j+1, hj⟩ : Fin M))
    (fun x : Fin M => u x ^ p350_wt L (p350_bk P.1 j) x)]
  refine Finset.prod_congr rfl (fun x _ => ?_)
  have e2 := congrFun e (Equiv.swap (⟨j, by omega⟩ : Fin M) (⟨j+1, hj⟩ : Fin M) x)
  simp only [Function.comp_apply, Equiv.swap_apply_self] at e2
  rw [Function.comp_apply, e2]

/-- (SYM) -/
theorem p350_S_symm {R : Type*} [CommRing R] (nu mu : ℕ → ℕ) (M L : ℕ) (w : Equiv.Perm (Fin M))
    (u : Fin M → R) : p350_S nu mu M L (u ∘ w) = p350_S nu mu M L u := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    have e : u ∘ w = u := funext (fun x => x.elim0)
    rw [e]
  · obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
    have hw : w ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top w
    revert u
    refine Submonoid.closure_induction
      (motive := fun (x : Equiv.Perm (Fin (n+1))) _ =>
        ∀ u : Fin (n+1) → R, p350_S nu mu (n+1) L (u ∘ ⇑x) = p350_S nu mu (n+1) L u)
      ?_ ?_ ?_ hw
    · rintro x ⟨i, rfl⟩ u
      exact p350_S_swap nu mu (n+1) L i.1 (by omega) u
    · intro u
      rfl
    · intro x y _ _ hx hy u
      have e : u ∘ ⇑(x * y) = (u ∘ ⇑x) ∘ ⇑y := rfl
      rw [e, hy, hx]

theorem p350_alt_mul_S {R : Type*} [CommRing R] (nu mu : ℕ → ℕ) (M L : ℕ) (u : Fin M → R)
    (e0 : Fin M → ℕ) :
    p350_alt M u e0 * p350_S nu mu M L u
      = ∑ P : p350_Pat nu mu M L, p350_alt M u (fun j => e0 j + p350_wt L P.1 j) := by
  unfold p350_alt
  simp only [Matrix.det_apply', Matrix.of_apply]
  rw [Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [← p350_S_symm nu mu M L w u]
  unfold p350_S
  rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  rw [← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [Function.comp_apply, pow_add]

open Classical in
/-- the sign-reversing involution on patterns (identity on Yamanouchi patterns) -/
noncomputable def p350_Jp {nu mu : ℕ → ℕ} {M L : ℕ} (lam : ℕ → ℕ) (hlam : Antitone lam)
    (P : p350_Pat nu mu M L) : p350_Pat nu mu M L :=
  if h : ¬ p350_Yam lam P.1 then
    ⟨p350_J1 lam P.1 (p350_first_exists P.2 hlam h).choose
        (p350_first_exists P.2 hlam h).choose_spec.choose,
      p350_J1_isPat P.2 hlam (p350_first_exists P.2 hlam h).choose_spec.choose_spec⟩
  else P

theorem p350_Jp_spec {nu mu : ℕ → ℕ} {M L : ℕ} (lam : ℕ → ℕ) (hlam : Antitone lam)
    (P : p350_Pat nu mu M L) (h : ¬ p350_Yam lam P.1) :
    ∃ j r, p350_First lam P.1 j r ∧ (p350_Jp lam hlam P).1 = p350_J1 lam P.1 j r := by
  refine ⟨_, _, (p350_first_exists P.2 hlam h).choose_spec.choose_spec, ?_⟩
  unfold p350_Jp
  rw [dif_pos h]

theorem p350_Jp_bad {nu mu : ℕ → ℕ} {M L : ℕ} (lam : ℕ → ℕ) (hlam : Antitone lam)
    (P : p350_Pat nu mu M L) (h : ¬ p350_Yam lam P.1) : ¬ p350_Yam lam (p350_Jp lam hlam P).1 := by
  obtain ⟨j, r, hF, e⟩ := p350_Jp_spec lam hlam P h
  rw [e]
  exact fun hY => hY j r (p350_J1_first P.2 hlam hF).1

theorem p350_Jp_Jp {nu mu : ℕ → ℕ} {M L : ℕ} (lam : ℕ → ℕ) (hlam : Antitone lam)
    (P : p350_Pat nu mu M L) (h : ¬ p350_Yam lam P.1) :
    p350_Jp lam hlam (p350_Jp lam hlam P) = P := by
  obtain ⟨j, r, hF, e⟩ := p350_Jp_spec lam hlam P h
  obtain ⟨j', r', hF', e'⟩ := p350_Jp_spec lam hlam (p350_Jp lam hlam P) (p350_Jp_bad lam hlam P h)
  have hF2 := p350_J1_first P.2 hlam hF
  rw [e] at hF'
  obtain ⟨rfl, rfl⟩ := p350_first_unique hF2 hF'
  apply Subtype.ext
  rw [e', e]
  exact p350_J1_J1 P.2 hlam hF

/-- (J3) on exponent vectors -/
theorem p350_Jp_expo {nu mu : ℕ → ℕ} {M L : ℕ} (lam : ℕ → ℕ) (hlam : Antitone lam)
    (P : p350_Pat nu mu M L) (h : ¬ p350_Yam lam P.1) :
    ∃ a b : Fin M, a ≠ b ∧
      (fun x : Fin M => lam x + (M - 1 - x) + p350_wt L (p350_Jp lam hlam P).1 x)
        = (fun x : Fin M => lam x + (M - 1 - x) + p350_wt L P.1 x) ∘ Equiv.swap a b := by
  obtain ⟨j, r, hF, e⟩ := p350_Jp_spec lam hlam P h
  have hj := p350_V_bound P.2 hlam hF.1
  have hw := p350_J1_wt (L := L) P.2 hlam hF
  refine ⟨⟨j, by omega⟩, ⟨j+1, hj⟩, fun hh => by simp only [Fin.mk.injEq, Nat.left_eq_add, one_ne_zero] at hh, ?_⟩
  rw [e]
  refine p350_swap_fun M j hj (fun x => lam x + (M - 1 - x) + p350_wt L (p350_J1 lam P.1 j r) x)
    (fun x => lam x + (M - 1 - x) + p350_wt L P.1 x) ?_ ?_ ?_
  · have h1 := hw.1
    show lam j + (M - 1 - j) + p350_wt L (p350_J1 lam P.1 j r) j
      = lam (j+1) + (M - 1 - (j+1)) + p350_wt L P.1 (j+1)
    omega
  · have h1 := hw.2.1
    show lam (j+1) + (M - 1 - (j+1)) + p350_wt L (p350_J1 lam P.1 j r) (j+1)
      = lam j + (M - 1 - j) + p350_wt L P.1 j
    omega
  · intro x hx1 hx2
    show lam x + (M - 1 - x) + p350_wt L (p350_J1 lam P.1 j r) x = lam x + (M - 1 - x) + p350_wt L P.1 x
    rw [hw.2.2 x hx1 hx2]

open Classical in
/-- (ST) Stembridge's theorem (row-reading variant) -/
theorem p350_stembridge {R : Type*} [CommRing R] (lam nu mu : ℕ → ℕ) (M L : ℕ) (hlam : Antitone lam)
    (u : Fin M → R) :
    p350_alt M u (fun j => lam j + (M - 1 - j)) * p350_S nu mu M L u
      = ∑ P ∈ Finset.univ.filter (fun P : p350_Pat nu mu M L => p350_Yam lam P.1),
          p350_alt M u (fun j => lam j + (M - 1 - j) + p350_wt L P.1 j) := by
  rw [p350_alt_mul_S, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun P : p350_Pat nu mu M L => p350_Yam lam P.1)]
  have hz : ∑ P ∈ Finset.univ.filter (fun P : p350_Pat nu mu M L => ¬ p350_Yam lam P.1),
      p350_alt M u (fun j => lam j + (M - 1 - j) + p350_wt L P.1 j) = 0 := by
    refine Finset.sum_involution (fun P _ => p350_Jp lam hlam P) ?_ ?_ ?_ ?_
    · intro P hP
      have hbad := (Finset.mem_filter.mp hP).2
      obtain ⟨a, b, hab, e⟩ := p350_Jp_expo (L := L) lam hlam P hbad
      rw [e, p350_alt_swap M u _ a b hab]
      exact add_neg_cancel _
    · intro P hP hne hfix
      have hbad := (Finset.mem_filter.mp hP).2
      obtain ⟨a, b, hab, e⟩ := p350_Jp_expo (L := L) lam hlam P hbad
      rw [hfix] at e
      apply hne
      refine p350_alt_eq_zero M u _ a b hab ?_
      have e2 := congrFun e a
      simp only [Function.comp_apply, Equiv.swap_apply_left] at e2
      exact e2
    · intro P hP
      have hbad := (Finset.mem_filter.mp hP).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p350_Jp_bad lam hlam P hbad⟩
    · intro P hP
      have hbad := (Finset.mem_filter.mp hP).2
      exact p350_Jp_Jp lam hlam P hbad
  rw [hz, add_zero]

/-! ## M4: uniqueness of the Yamanouchi pattern of straight shape, bialternant, coefficients -/

/-- the zero vector -/
def p350_z : ℕ → ℕ := fun _ => 0

theorem p350_z_apply (i : ℕ) : p350_z i = 0 := rfl

theorem p350_z_anti : Antitone p350_z := fun _ _ _ => le_rfl

theorem p350_pat0_zero {mu : ℕ → ℕ} {M L : ℕ} {P : ℕ → ℕ → ℕ} (h : p350_IsPat p350_z mu M L P) :
    ∀ j i, j ≤ i → P j i = 0 := by
  intro j
  induction j with
  | zero =>
    intro i _
    rw [h.h0]
    rfl
  | succ j ih =>
    intro i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have h1 := (h.hil j k).2
    have h2 := ih k (by omega)
    omega

theorem p350_ps_eq_of_le (n : ℕ) (p q : ℕ → ℕ) (hpq : ∀ i, p i ≤ q i)
    (h : p350_ps n q ≤ p350_ps n p) : ∀ i, i < n → p i = q i := by
  induction n with
  | zero =>
    intro i hi
    omega
  | succ n ih =>
    rw [p350_ps_succ, p350_ps_succ] at h
    have h1 := p350_ps_le n p q hpq
    have h2 := hpq n
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h3 | h3
    · exact ih (by omega) i h3
    · subst h3
      omega

theorem p350_yam0_step {mu : ℕ → ℕ} {M L : ℕ} {P : ℕ → ℕ → ℕ} (h : p350_IsPat p350_z mu M L P)
    (hY : p350_Yam p350_z P) : ∀ j i, i < j → P (j+1) i = P j i := by
  intro j
  induction j with
  | zero =>
    intro i hi
    omega
  | succ j ih =>
    have hV := hY j j
    unfold p350_V at hV
    have e : p350_ps j (P (j+1)) = p350_ps j (P j) := p350_ps_congr j _ _ (fun i hi => ih i hi)
    rw [e, p350_z_apply, p350_z_apply] at hV
    have h1 : p350_ps (j+1) (P (j+1+1)) ≤ p350_ps (j+1) (P (j+1)) := by omega
    intro i hi
    exact (p350_ps_eq_of_le (j+1) (P (j+1)) (P (j+1+1)) (fun i => (h.hil (j+1) i).1) h1 i hi).symm

theorem p350_yam0_eq {mu : ℕ → ℕ} {M L : ℕ} {P : ℕ → ℕ → ℕ} (h : p350_IsPat p350_z mu M L P)
    (hY : p350_Yam p350_z P) (j i : ℕ) : P j i = if i < j then mu i else 0 := by
  by_cases hij : i < j
  · rw [if_pos hij]
    have hconst : ∀ d, P (j + d) i = P j i := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [← ih]
        exact p350_yam0_step h hY (j+d) i (by omega)
    rw [← hconst M, h.hM (j+M) (by omega)]
  · rw [if_neg hij]
    exact p350_pat0_zero h j i (by omega)

/-- the canonical (superstandard) pattern of straight shape -/
def p350_can (mu : ℕ → ℕ) : ℕ → ℕ → ℕ := fun j i => if i < j then mu i else 0

theorem p350_can_ps (mu : ℕ → ℕ) (j n : ℕ) : p350_ps n (p350_can mu j) = p350_ps (min n j) mu := by
  induction n with
  | zero =>
    rw [Nat.zero_min, p350_ps_zero, p350_ps_zero]
  | succ n ih =>
    rw [p350_ps_succ, ih]
    by_cases hn : n < j
    · have e1 : min (n+1) j = min n j + 1 := by omega
      have e2 : min n j = n := by omega
      rw [e1, p350_ps_succ, e2]
      unfold p350_can
      rw [if_pos hn]
    · have e1 : min (n+1) j = min n j := by omega
      rw [e1]
      unfold p350_can
      rw [if_neg hn, Nat.add_zero]

theorem p350_can_isPat (mu : ℕ → ℕ) (M L : ℕ) (hmu : Antitone mu) (hM : ∀ i, M ≤ i → mu i = 0)
    (hL : ∀ i, L ≤ i → mu i = 0) : p350_IsPat p350_z mu M L (p350_can mu) := by
  refine ⟨?_, ?_, ?_, hL⟩
  · funext i
    unfold p350_can
    rw [if_neg (by omega)]
    rfl
  · intro j hj
    funext i
    unfold p350_can
    by_cases h : i < j
    · rw [if_pos h]
    · rw [if_neg h]
      exact (hM i (by omega)).symm
  · intro j i
    have h1 := hmu (Nat.le_add_right i 1)
    unfold p350_can
    constructor
    · split_ifs <;> omega
    · split_ifs <;> omega

theorem p350_can_yam (mu : ℕ → ℕ) (hmu : Antitone mu) : p350_Yam p350_z (p350_can mu) := by
  intro j r hV
  unfold p350_V at hV
  rw [p350_can_ps, p350_can_ps, p350_can_ps, p350_can_ps, p350_z_apply, p350_z_apply] at hV
  rcases lt_trichotomy r j with h | h | h
  · rw [show min r (j+1) = r by omega, show min (r+1) (j+1) = r+1 by omega,
      show min (r+1) (j+1+1) = r+1 by omega, show min r j = r by omega] at hV
    omega
  · subst h
    rw [show min r (r+1) = r by omega, show min (r+1) (r+1) = r+1 by omega,
      show min (r+1) (r+1+1) = r+1 by omega, show min r r = r by omega] at hV
    omega
  · rw [show min r (j+1) = j+1 by omega, show min (r+1) (j+1) = j+1 by omega,
      show min (r+1) (j+1+1) = j+1+1 by omega, show min r j = j by omega] at hV
    rw [p350_ps_succ (j+1) mu, p350_ps_succ j mu] at hV
    have h1 := hmu (Nat.le_add_right j 1)
    omega

theorem p350_can_wt (mu : ℕ → ℕ) (L : ℕ) (hL : ∀ i, L ≤ i → mu i = 0) (j : ℕ) :
    p350_wt L (p350_can mu) j = mu j := by
  unfold p350_wt
  rw [p350_can_ps, p350_can_ps]
  by_cases h : j < L
  · rw [show min L (j+1) = j+1 by omega, show min L j = j by omega, p350_ps_succ]
    omega
  · rw [show min L (j+1) = L by omega, show min L j = L by omega, hL j (by omega)]
    omega

open Classical in
/-- (U) -/
theorem p350_yam0_filter (mu : ℕ → ℕ) (M L : ℕ) (hmu : Antitone mu) (hM : ∀ i, M ≤ i → mu i = 0)
    (hL : ∀ i, L ≤ i → mu i = 0) :
    Finset.univ.filter (fun P : p350_Pat p350_z mu M L => p350_Yam p350_z P.1)
      = {⟨p350_can mu, p350_can_isPat mu M L hmu hM hL⟩} := by
  ext P
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hY
    apply Subtype.ext
    funext j i
    exact p350_yam0_eq P.2 hY j i
  · intro h
    rw [h]
    exact p350_can_yam mu hmu

/-- (BA) the bialternant formula -/
theorem p350_BA {R : Type*} [CommRing R] (mu : ℕ → ℕ) (M L : ℕ) (hmu : Antitone mu)
    (hM : ∀ i, M ≤ i → mu i = 0) (hL : ∀ i, L ≤ i → mu i = 0) (u : Fin M → R) :
    p350_alt M u (fun j : Fin M => M - 1 - (j : ℕ)) * p350_S p350_z mu M L u
      = p350_alt M u (fun j : Fin M => mu j + (M - 1 - (j : ℕ))) := by
  have h := p350_stembridge p350_z p350_z mu M L p350_z_anti u
  rw [p350_yam0_filter mu M L hmu hM hL, Finset.sum_singleton] at h
  have e1 : (fun j : Fin M => p350_z j + (M - 1 - (j : ℕ))) = fun j : Fin M => M - 1 - (j : ℕ) := by
    funext j
    rw [p350_z_apply, Nat.zero_add]
  have e2 : (fun j : Fin M => p350_z j + (M - 1 - (j : ℕ)) + p350_wt L (p350_can mu) j)
      = fun j : Fin M => mu j + (M - 1 - (j : ℕ)) := by
    funext j
    rw [p350_z_apply, Nat.zero_add, p350_can_wt mu L hL, Nat.add_comm]
  rw [e1, e2] at h
  exact h

/-- monomial with a given exponent vector -/
noncomputable def p350_mono (M : ℕ) (e : Fin M → ℕ) : Fin M →₀ ℕ := ∑ i : Fin M, Finsupp.single i (e i)

theorem p350_perm_mono_apply (M : ℕ) (e : Fin M → ℕ) (w : Equiv.Perm (Fin M)) (k : Fin M) :
    (∑ i : Fin M, Finsupp.single (w i) (e i)) k = e (w.symm k) := by
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (w.symm k)]
  · rw [Equiv.apply_symm_apply, Finsupp.single_eq_same]
  · intro b _ hb
    refine Finsupp.single_eq_of_ne ?_
    intro h
    apply hb
    rw [h, Equiv.symm_apply_apply]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem p350_mono_apply (M : ℕ) (e : Fin M → ℕ) (k : Fin M) : p350_mono M e k = e k :=
  p350_perm_mono_apply M e 1 k

theorem p350_perm_eq_one (M : ℕ) (e e' : Fin M → ℕ) (he : StrictAnti e) (he' : StrictAnti e')
    (w : Equiv.Perm (Fin M)) (h : ∀ k, e (w.symm k) = e' k) : w = 1 := by
  have hmono : ∀ (f f' : Fin M → ℕ), StrictAnti f → StrictAnti f' → ∀ t : Fin M → Fin M,
      (∀ k, f (t k) = f' k) → StrictMono t := by
    intro f f' hf hf' t ht a b hab
    by_contra hcon
    have h1 : t b ≤ t a := not_lt.mp hcon
    have h2 := hf.antitone h1
    rw [ht, ht] at h2
    exact absurd (hf' hab) (not_lt.mpr h2)
  have h1 : StrictMono w.symm := hmono e e' he he' w.symm h
  have h2 : StrictMono w := hmono e' e he' he w (fun k => by
    have h3 := h (w k)
    rw [Equiv.symm_apply_apply] at h3
    exact h3.symm)
  apply Equiv.ext
  intro x
  have a1 : x ≤ w x := h2.le_apply
  have a2 : w x ≤ w.symm (w x) := h1.le_apply
  rw [Equiv.symm_apply_apply] at a2
  exact le_antisymm a2 a1

theorem p350_alt_X (A : Type*) [CommRing A] (M : ℕ) (e : Fin M → ℕ) :
    p350_alt M (MvPolynomial.X : Fin M → MvPolynomial (Fin M) A) e
      = ∑ w : Equiv.Perm (Fin M), MvPolynomial.C (((Equiv.Perm.sign w : ℤˣ) : ℤ) : A)
          * MvPolynomial.monomial (∑ i : Fin M, Finsupp.single (w i) (e i)) 1 := by
  unfold p350_alt
  rw [Matrix.det_apply']
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [map_intCast (MvPolynomial.C : A →+* MvPolynomial (Fin M) A), MvPolynomial.monomial_sum_one]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Matrix.of_apply, MvPolynomial.X_pow_eq_monomial]

/-- (A3) -/
theorem p350_coeff_alt (A : Type*) [CommRing A] (M : ℕ) (e e' : Fin M → ℕ) (he : StrictAnti e)
    (he' : StrictAnti e') :
    MvPolynomial.coeff (p350_mono M e')
        (p350_alt M (MvPolynomial.X : Fin M → MvPolynomial (Fin M) A) e)
      = if e = e' then 1 else 0 := by
  classical
  rw [p350_alt_X, MvPolynomial.coeff_sum, Finset.sum_eq_single (1 : Equiv.Perm (Fin M))]
  · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, Equiv.Perm.sign_one]
    have e1 : (∑ i : Fin M, Finsupp.single ((1 : Equiv.Perm (Fin M)) i) (e i)) = p350_mono M e := rfl
    rw [e1]
    by_cases hee : e = e'
    · rw [if_pos hee, if_pos (by rw [hee])]
      simp only [Units.val_one, Int.cast_one, mul_one]
    · rw [if_neg hee, if_neg, mul_zero]
      intro hm
      apply hee
      funext k
      have h1 := DFunLike.congr_fun hm k
      rw [p350_mono_apply, p350_mono_apply] at h1
      exact h1
  · intro w _ hw
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, if_neg, mul_zero]
    intro hm
    apply hw
    refine p350_perm_eq_one M e e' he he' w (fun k => ?_)
    have h1 := DFunLike.congr_fun hm k
    rw [p350_perm_mono_apply, p350_mono_apply] at h1
    exact h1
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### general product rule (GP), linear independence (LI) -/

theorem p350_S_map {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (nu mu : ℕ → ℕ)
    (M L : ℕ) (u : Fin M → R) :
    f (p350_S nu mu M L u) = p350_S nu mu M L (fun j => f (u j)) := by
  unfold p350_S
  rw [map_sum]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  rw [map_prod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [map_pow]

/-- the vector `lam + wt P`, cut off at `M` -/
def p350_pi (M L : ℕ) (lam : ℕ → ℕ) (P : ℕ → ℕ → ℕ) : ℕ → ℕ :=
  fun j => if j < M then lam j + p350_wt L P j else 0

theorem p350_pi_anti {nu mu : ℕ → ℕ} {M L : ℕ} {P : ℕ → ℕ → ℕ} (h : p350_IsPat nu mu M L P)
    {lam : ℕ → ℕ} (hY : p350_Yam lam P) : Antitone (p350_pi M L lam P) := by
  refine antitone_nat_of_succ_le (fun n => ?_)
  unfold p350_pi
  by_cases hn : n + 1 < M
  · rw [if_pos hn, if_pos (by omega)]
    exact p350_yam_wt h hY n
  · rw [if_neg hn]
    exact Nat.zero_le _

theorem p350_pi_zero (M L : ℕ) (lam : ℕ → ℕ) (P : ℕ → ℕ → ℕ) (i : ℕ) (hi : M ≤ i) :
    p350_pi M L lam P i = 0 := if_neg (by omega)

theorem p350_rho_strictAnti (M : ℕ) : StrictAnti (fun j : Fin M => M - 1 - (j : ℕ)) := by
  intro a b hab
  have h2 : (a : ℕ) < b := hab
  have h3 := b.2
  show M - 1 - (b : ℕ) < M - 1 - (a : ℕ)
  omega

theorem p350_expo_strictAnti (M : ℕ) (p : ℕ → ℕ) (hp : Antitone p) :
    StrictAnti (fun j : Fin M => p j + (M - 1 - (j : ℕ))) := by
  intro a b hab
  have h2 : (a : ℕ) < b := hab
  have h1 := hp (le_of_lt h2)
  have h3 := b.2
  show p b + (M - 1 - (b : ℕ)) < p a + (M - 1 - (a : ℕ))
  omega

theorem p350_alt_rho_ne_zero (A : Type*) [CommRing A] [Nontrivial A] (M : ℕ) :
    p350_alt M (MvPolynomial.X : Fin M → MvPolynomial (Fin M) A) (fun j : Fin M => M - 1 - (j : ℕ)) ≠ 0 := by
  intro h
  have h1 := p350_coeff_alt A M _ _ (p350_rho_strictAnti M) (p350_rho_strictAnti M)
  rw [h, MvPolynomial.coeff_zero, if_pos rfl] at h1
  exact zero_ne_one h1

open Classical in
theorem p350_GP_univ (lam nu mu : ℕ → ℕ) (M L : ℕ) (hML : M ≤ L) (hlam : Antitone lam)
    (hlamM : ∀ i, M ≤ i → lam i = 0) :
    p350_S p350_z lam M L (MvPolynomial.X : Fin M → MvPolynomial (Fin M) ℤ)
        * p350_S nu mu M L (MvPolynomial.X : Fin M → MvPolynomial (Fin M) ℤ)
      = ∑ P ∈ Finset.univ.filter (fun P : p350_Pat nu mu M L => p350_Yam lam P.1),
          p350_S p350_z (p350_pi M L lam P.1) M L (MvPolynomial.X : Fin M → MvPolynomial (Fin M) ℤ) := by
  apply mul_left_cancel₀ (p350_alt_rho_ne_zero ℤ M)
  rw [← mul_assoc, p350_BA lam M L hlam hlamM (fun i hi => hlamM i (by omega)),
    p350_stembridge lam nu mu M L hlam, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun P hP => ?_)
  have hY := (Finset.mem_filter.mp hP).2
  rw [p350_BA (p350_pi M L lam P.1) M L (p350_pi_anti P.2 hY) (p350_pi_zero M L lam P.1)
    (fun i hi => p350_pi_zero M L lam P.1 i (by omega))]
  congr 1
  funext j
  unfold p350_pi
  rw [if_pos j.2]
  omega

open Classical in
/-- (GP) -/
theorem p350_GP {R : Type*} [CommRing R] (lam nu mu : ℕ → ℕ) (M L : ℕ) (hML : M ≤ L)
    (hlam : Antitone lam) (hlamM : ∀ i, M ≤ i → lam i = 0) (u : Fin M → R) :
    p350_S p350_z lam M L u * p350_S nu mu M L u
      = ∑ P ∈ Finset.univ.filter (fun P : p350_Pat nu mu M L => p350_Yam lam P.1),
          p350_S p350_z (p350_pi M L lam P.1) M L u := by
  have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) u)
    (p350_GP_univ lam nu mu M L hML hlam hlamM)
  rw [map_mul, map_sum, p350_S_map, p350_S_map] at h
  simp only [p350_S_map, MvPolynomial.eval₂Hom_X'] at h
  exact h

theorem p350_LI_coeff (A : Type*) [CommRing A] (M L : ℕ) (hML : M ≤ L)
    (T : Finset OMA.S_mo_87328.Part) (hT : ∀ n ∈ T, ∀ i, M ≤ i → n.1 i = 0)
    (f : OMA.S_mo_87328.Part → A) (n0 : OMA.S_mo_87328.Part) (hn0 : n0 ∈ T) :
    MvPolynomial.coeff (p350_mono M (fun j : Fin M => n0.1 j + (M - 1 - (j : ℕ))))
      (p350_alt M (MvPolynomial.X : Fin M → MvPolynomial (Fin M) A) (fun j : Fin M => M - 1 - (j : ℕ)) *
        ∑ n ∈ T, MvPolynomial.C (f n) *
          p350_S p350_z n.1 M L (MvPolynomial.X : Fin M → MvPolynomial (Fin M) A)) = f n0 := by
  classical
  rw [Finset.mul_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single n0]
  · rw [mul_left_comm, p350_BA n0.1 M L n0.2.1 (hT n0 hn0) (fun i hi => hT n0 hn0 i (by omega)),
      MvPolynomial.coeff_C_mul, p350_coeff_alt A M _ _ (p350_expo_strictAnti M n0.1 n0.2.1)
        (p350_expo_strictAnti M n0.1 n0.2.1), if_pos rfl, mul_one]
  · intro n hn hne
    rw [mul_left_comm, p350_BA n.1 M L n.2.1 (hT n hn) (fun i hi => hT n hn i (by omega)),
      MvPolynomial.coeff_C_mul, p350_coeff_alt A M _ _ (p350_expo_strictAnti M n.1 n.2.1)
        (p350_expo_strictAnti M n0.1 n0.2.1), if_neg, mul_zero]
    intro hfun
    apply hne
    apply Subtype.ext
    funext i
    by_cases hi : i < M
    · have h1 := congrFun hfun ⟨i, hi⟩
      have h2 : n.1 i + (M - 1 - i) = n0.1 i + (M - 1 - i) := h1
      omega
    · rw [hT n hn i (by omega), hT n0 hn0 i (by omega)]
  · intro h
    exact absurd hn0 h

/-- (LI) -/
theorem p350_LI (A : Type*) [CommRing A] (M L : ℕ) (hML : M ≤ L)
    (T : Finset OMA.S_mo_87328.Part) (hT : ∀ n ∈ T, ∀ i, M ≤ i → n.1 i = 0)
    (f g : OMA.S_mo_87328.Part → A)
    (h : ∑ n ∈ T, MvPolynomial.C (f n) *
          p350_S p350_z n.1 M L (MvPolynomial.X : Fin M → MvPolynomial (Fin M) A)
       = ∑ n ∈ T, MvPolynomial.C (g n) *
          p350_S p350_z n.1 M L (MvPolynomial.X : Fin M → MvPolynomial (Fin M) A)) :
    ∀ n ∈ T, f n = g n := by
  intro n hn
  rw [← p350_LI_coeff A M L hML T hT f n hn, ← p350_LI_coeff A M L hML T hT g n hn, h]

/-! ### the box of partitions and the counting forms (PRG), (SKG) -/

def p350_inBox (D : ℕ) (p : OMA.S_mo_87328.Part) : Prop := (∀ i, p.1 i ≤ D) ∧ ∀ i, D ≤ i → p.1 i = 0

theorem p350_box_finite (D : ℕ) : {p : OMA.S_mo_87328.Part | p350_inBox D p}.Finite := by
  have hfin : Finite {p : OMA.S_mo_87328.Part // p350_inBox D p} := by
    let f : {p : OMA.S_mo_87328.Part // p350_inBox D p} → (Fin D → Fin (D+1)) :=
      fun p i => ⟨p.1.1 i, Nat.lt_succ_of_le (p.2.1 i)⟩
    refine Finite.of_injective f ?_
    intro p q hpq
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases hi : i < D
    · exact congrArg Fin.val (congrFun hpq ⟨i, hi⟩)
    · rw [p.2.2 i (by omega), q.2.2 i (by omega)]
  exact Set.finite_coe_iff.mp hfin

noncomputable def p350_Box (D : ℕ) : Finset OMA.S_mo_87328.Part := (p350_box_finite D).toFinset

theorem p350_mem_Box (D : ℕ) (p : OMA.S_mo_87328.Part) : p ∈ p350_Box D ↔ p350_inBox D p := by
  unfold p350_Box
  rw [Set.Finite.mem_toFinset]
  rfl

theorem p350_anti_ps_ge (p : ℕ → ℕ) (hp : Antitone p) (i : ℕ) (hi : 1 ≤ p i) :
    ∀ n, n ≤ i + 1 → n ≤ p350_ps n p := by
  intro n
  induction n with
  | zero =>
    intro _
    exact Nat.zero_le _
  | succ n ih =>
    intro hn
    rw [p350_ps_succ]
    have h1 := ih (by omega)
    have h2 := hp (show n ≤ i by omega)
    omega

theorem p350_box_of_size (p : OMA.S_mo_87328.Part) (D M : ℕ) (hM : ∀ i, M ≤ i → p.1 i = 0)
    (hD : p350_ps M p.1 ≤ D) : p350_inBox D p := by
  have hall : ∀ n, p350_ps n p.1 ≤ D := by
    intro n
    rcases le_total n M with h | h
    · exact (p350_ps_mono p.1 h).trans hD
    · rw [p350_ps_zero_beyond M p.1 hM n h]
      exact hD
  constructor
  · intro i
    have h1 := hall (i+1)
    rw [p350_ps_succ] at h1
    omega
  · intro i hi
    by_contra hne
    have h1 := p350_anti_ps_ge p.1 p.2.1 i (by omega) (i+1) le_rfl
    have h2 := hall (i+1)
    omega

theorem p350_ps_z (n : ℕ) : p350_ps n p350_z = 0 := Finset.sum_eq_zero (fun _ _ => rfl)

theorem p350_wt_sum {nu mu : ℕ → ℕ} {M L : ℕ} {P : ℕ → ℕ → ℕ} (h : p350_IsPat nu mu M L P) :
    ∑ j ∈ Finset.range M, p350_wt L P j = p350_ps L mu - p350_ps L nu := by
  have h1 := Finset.sum_range_tsub (f := fun j => p350_ps L (P j))
    (monotone_nat_of_le_succ (fun n => p350_pat_ps_le h L (Nat.le_add_right n 1))) M
  rw [h.hM M le_rfl, h.h0] at h1
  exact h1

theorem p350_pi_ps (M L : ℕ) (lam : ℕ → ℕ) (P : ℕ → ℕ → ℕ) :
    p350_ps M (p350_pi M L lam P) = p350_ps M lam + ∑ j ∈ Finset.range M, p350_wt L P j := by
  unfold p350_ps
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  unfold p350_pi
  rw [if_pos (Finset.mem_range.mp hj)]

def p350_piPart {nu mu : ℕ → ℕ} {M L : ℕ} (lam : ℕ → ℕ) (P : p350_Pat nu mu M L)
    (hY : p350_Yam lam P.1) : OMA.S_mo_87328.Part :=
  ⟨p350_pi M L lam P.1, p350_pi_anti P.2 hY, ⟨M, fun i hi => p350_pi_zero M L lam P.1 i hi⟩⟩

theorem p350_piPart_box {nu mu : ℕ → ℕ} {M L : ℕ} (lam : ℕ → ℕ) (P : p350_Pat nu mu M L)
    (hY : p350_Yam lam P.1) (D : ℕ) (hD : p350_ps M lam + p350_ps L mu ≤ D) :
    p350_piPart lam P hY ∈ p350_Box D := by
  rw [p350_mem_Box]
  refine p350_box_of_size _ D M (fun i hi => p350_pi_zero M L lam P.1 i hi) ?_
  show p350_ps M (p350_pi M L lam P.1) ≤ D
  rw [p350_pi_ps, p350_wt_sum P.2]
  omega

open Classical in
/-- number of `lam`-Yamanouchi patterns from `nu` to `mu` with `lam + weight = r` -/
noncomputable def p350_G (lam nu mu : ℕ → ℕ) (M L : ℕ) (r : ℕ → ℕ) : ℕ :=
  (Finset.univ.filter (fun P : p350_Pat nu mu M L => p350_Yam lam P.1 ∧ p350_pi M L lam P.1 = r)).card

open Classical in
theorem p350_regroup {R : Type*} [CommRing R] (lam nu mu : ℕ → ℕ) (M L D : ℕ)
    (hD : p350_ps M lam + p350_ps L mu ≤ D) (F : (ℕ → ℕ) → R) :
    ∑ P ∈ Finset.univ.filter (fun P : p350_Pat nu mu M L => p350_Yam lam P.1), F (p350_pi M L lam P.1)
      = ∑ r ∈ p350_Box D, (p350_G lam nu mu M L r.1 : R) * F r.1 := by
  let g : p350_Pat nu mu M L → OMA.S_mo_87328.Part := fun P =>
    if hY : p350_Yam lam P.1 then p350_piPart lam P hY else ⟨p350_z, p350_z_anti, ⟨0, fun _ _ => rfl⟩⟩
  have hgY : ∀ (P : p350_Pat nu mu M L) (hY : p350_Yam lam P.1), g P = p350_piPart lam P hY :=
    fun P hY => dif_pos hY
  have hg : ∀ P ∈ Finset.univ.filter (fun P : p350_Pat nu mu M L => p350_Yam lam P.1),
      g P ∈ p350_Box D := by
    intro P hP
    have hY := (Finset.mem_filter.mp hP).2
    rw [hgY P hY]
    exact p350_piPart_box lam P hY D hD
  rw [← Finset.sum_fiberwise_of_maps_to hg]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hset : (Finset.univ.filter (fun P : p350_Pat nu mu M L => p350_Yam lam P.1)).filter
        (fun P => g P = r)
      = Finset.univ.filter (fun P : p350_Pat nu mu M L => p350_Yam lam P.1 ∧ p350_pi M L lam P.1 = r.1) := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr (fun P _ => ?_)
    constructor
    · rintro ⟨hY, hgP⟩
      refine ⟨hY, ?_⟩
      rw [← hgP, hgY P hY]
      rfl
    · rintro ⟨hY, hpi⟩
      refine ⟨hY, ?_⟩
      rw [hgY P hY]
      exact Subtype.ext hpi
  rw [hset, Finset.sum_congr rfl (g := fun _ => F r.1)
    (fun P hP => by rw [(Finset.mem_filter.mp hP).2.2]), Finset.sum_const, nsmul_eq_mul]
  rfl

/-- (PRG) -/
theorem p350_PRG {R : Type*} [CommRing R] (lam nu mu : ℕ → ℕ) (M L D : ℕ) (hML : M ≤ L)
    (hlam : Antitone lam) (hlamM : ∀ i, M ≤ i → lam i = 0)
    (hD : p350_ps M lam + p350_ps L mu ≤ D) (u : Fin M → R) :
    p350_S p350_z lam M L u * p350_S nu mu M L u
      = ∑ r ∈ p350_Box D, (p350_G lam nu mu M L r.1 : R) * p350_S p350_z r.1 M L u := by
  rw [p350_GP lam nu mu M L hML hlam hlamM u]
  exact p350_regroup lam nu mu M L D hD (fun r => p350_S p350_z r M L u)

theorem p350_S_zero {R : Type*} [CommRing R] (M L : ℕ) (u : Fin M → R) :
    p350_S p350_z p350_z M L u = 1 := by
  unfold p350_S
  have hP0 := p350_can_isPat p350_z M L p350_z_anti (fun _ _ => rfl) (fun _ _ => rfl)
  rw [Finset.sum_eq_single (⟨p350_can p350_z, hP0⟩ : p350_Pat p350_z p350_z M L)]
  · refine Finset.prod_eq_one (fun j _ => ?_)
    rw [p350_can_wt p350_z L (fun _ _ => rfl), p350_z_apply, pow_zero]
  · intro P _ hne
    exfalso
    apply hne
    apply Subtype.ext
    funext j i
    have h1 := p350_pat_le_mu P.2 j i
    rw [p350_z_apply] at h1
    have e : P.1 j i = 0 := by omega
    rw [e]
    show 0 = (if i < j then p350_z i else 0)
    split_ifs <;> rfl
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- (SKG) -/
theorem p350_SKG {R : Type*} [CommRing R] (nu mu : ℕ → ℕ) (M L D : ℕ) (hML : M ≤ L)
    (hD : p350_ps L mu ≤ D) (u : Fin M → R) :
    p350_S nu mu M L u
      = ∑ b ∈ p350_Box D, (p350_G p350_z nu mu M L b.1 : R) * p350_S p350_z b.1 M L u := by
  have h := p350_PRG p350_z nu mu M L D hML p350_z_anti (fun _ _ => rfl)
    (by rw [p350_ps_z]; omega) u
  rw [p350_S_zero, one_mul] at h
  exact h

/-! ## M5: splitting a pattern in two alphabets -/

theorem p350_row_anti {nu mu : ℕ → ℕ} {M L : ℕ} {P : ℕ → ℕ → ℕ} (h : p350_IsPat nu mu M L P)
    (j : ℕ) : Antitone (P j) :=
  antitone_nat_of_succ_le (fun i => ((h.hil j (i+1)).1).trans (h.hil j i).2)

def p350_rowPart {nu mu : ℕ → ℕ} {M L : ℕ} (P : p350_Pat nu mu M L) (j : ℕ) : OMA.S_mo_87328.Part :=
  ⟨P.1 j, p350_row_anti P.2 j, ⟨L, fun i hi => p350_pat_zero P.2 j i hi⟩⟩

def p350_left (M1 : ℕ) (P : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ := fun j => P (min j M1)

def p350_right (M1 : ℕ) (P : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ := fun j => P (M1 + j)

def p350_glue (M1 : ℕ) (p1 p2 : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ := fun j => if j ≤ M1 then p1 j else p2 (j - M1)

theorem p350_left_isPat {nu mu : ℕ → ℕ} {M1 M2 L : ℕ} {P : ℕ → ℕ → ℕ}
    (h : p350_IsPat nu mu (M1+M2) L P) (tau : ℕ → ℕ) (ht : P M1 = tau) :
    p350_IsPat nu tau M1 L (p350_left M1 P) := by
  subst ht
  refine ⟨?_, ?_, ?_, fun i hi => p350_pat_zero h M1 i hi⟩
  · unfold p350_left
    rw [Nat.zero_min]
    exact h.h0
  · intro j hj
    unfold p350_left
    rw [Nat.min_eq_right hj]
  · intro j
    unfold p350_left
    by_cases hj : j < M1
    · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
      exact h.hil j
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
      exact fun i => ⟨le_rfl, p350_row_anti h M1 (Nat.le_add_right i 1)⟩

theorem p350_right_isPat {nu mu : ℕ → ℕ} {M1 M2 L : ℕ} {P : ℕ → ℕ → ℕ}
    (h : p350_IsPat nu mu (M1+M2) L P) (tau : ℕ → ℕ) (ht : P M1 = tau) :
    p350_IsPat tau mu M2 L (p350_right M1 P) := by
  subst ht
  refine ⟨rfl, ?_, ?_, h.hL⟩
  · intro j hj
    exact h.hM (M1 + j) (by omega)
  · intro j
    exact h.hil (M1 + j)

theorem p350_glue_isPat {nu mu tau : ℕ → ℕ} {M1 M2 L : ℕ} {p1 p2 : ℕ → ℕ → ℕ}
    (h1 : p350_IsPat nu tau M1 L p1) (h2 : p350_IsPat tau mu M2 L p2) :
    p350_IsPat nu mu (M1+M2) L (p350_glue M1 p1 p2) := by
  have e0 : p1 M1 = p2 0 := by rw [h1.hM M1 le_rfl, h2.h0]
  refine ⟨?_, ?_, ?_, h2.hL⟩
  · unfold p350_glue
    rw [if_pos (Nat.zero_le _)]
    exact h1.h0
  · intro j hj
    unfold p350_glue
    by_cases hj1 : j ≤ M1
    · rw [if_pos hj1]
      have e1 : j = M1 := by omega
      rw [e1, e0]
      exact h2.hM 0 (by omega)
    · rw [if_neg hj1]
      exact h2.hM _ (by omega)
  · intro j
    unfold p350_glue
    rcases lt_trichotomy j M1 with hj | hj | hj
    · rw [if_pos (by omega), if_pos (by omega)]
      exact h1.hil j
    · subst hj
      rw [if_pos le_rfl, if_neg (by omega), Nat.add_sub_cancel_left, e0]
      exact h2.hil 0
    · rw [if_neg (by omega), if_neg (by omega), show j + 1 - M1 = j - M1 + 1 by omega]
      exact h2.hil (j - M1)

theorem p350_glue_left_right (M1 : ℕ) (P : ℕ → ℕ → ℕ) :
    p350_glue M1 (p350_left M1 P) (p350_right M1 P) = P := by
  funext j
  unfold p350_glue p350_left p350_right
  by_cases hj : j ≤ M1
  · rw [if_pos hj, Nat.min_eq_left hj]
  · rw [if_neg hj, show M1 + (j - M1) = j by omega]

theorem p350_left_glue {nu tau : ℕ → ℕ} {M1 L : ℕ} {p1 : ℕ → ℕ → ℕ}
    (h1 : p350_IsPat nu tau M1 L p1) (p2 : ℕ → ℕ → ℕ) :
    p350_left M1 (p350_glue M1 p1 p2) = p1 := by
  funext j
  show (if min j M1 ≤ M1 then p1 (min j M1) else p2 (min j M1 - M1)) = p1 j
  rw [if_pos (Nat.min_le_right j M1)]
  by_cases hj : j ≤ M1
  · rw [Nat.min_eq_left hj]
  · rw [Nat.min_eq_right (by omega), h1.hM M1 le_rfl, h1.hM j (by omega)]

theorem p350_right_glue {nu mu tau : ℕ → ℕ} {M1 M2 L : ℕ} {p1 p2 : ℕ → ℕ → ℕ}
    (h1 : p350_IsPat nu tau M1 L p1) (h2 : p350_IsPat tau mu M2 L p2) :
    p350_right M1 (p350_glue M1 p1 p2) = p2 := by
  funext j
  show (if M1 + j ≤ M1 then p1 (M1 + j) else p2 (M1 + j - M1)) = p2 j
  by_cases hj : j = 0
  · subst hj
    rw [if_pos (by omega), Nat.add_zero, h1.hM M1 le_rfl, h2.h0]
  · rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem p350_glue_row {nu tau : ℕ → ℕ} {M1 L : ℕ} {p1 : ℕ → ℕ → ℕ}
    (h1 : p350_IsPat nu tau M1 L p1) (p2 : ℕ → ℕ → ℕ) : p350_glue M1 p1 p2 M1 = tau := by
  unfold p350_glue
  rw [if_pos le_rfl]
  exact h1.hM M1 le_rfl

theorem p350_split_prod {R : Type*} [CommRing R] (M1 M2 L : ℕ) (P : ℕ → ℕ → ℕ)
    (u : Fin M1 → R) (v : Fin M2 → R) :
    ∏ j : Fin (M1 + M2), Fin.append u v j ^ p350_wt L P j
      = (∏ j : Fin M1, u j ^ p350_wt L (p350_left M1 P) j) *
        ∏ j : Fin M2, v j ^ p350_wt L (p350_right M1 P) j := by
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [Fin.append_left, Fin.val_castAdd]
    have hj := j.2
    unfold p350_wt p350_left
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
  · refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [Fin.append_right, Fin.val_natAdd]
    rfl

/-- (SPLIT) -/
theorem p350_split {R : Type*} [CommRing R] (nu mu : ℕ → ℕ) (M1 M2 L : ℕ)
    (T : Finset OMA.S_mo_87328.Part)
    (hT : ∀ P : p350_Pat nu mu (M1+M2) L, p350_rowPart P M1 ∈ T)
    (u : Fin M1 → R) (v : Fin M2 → R) :
    p350_S nu mu (M1+M2) L (Fin.append u v)
      = ∑ tau ∈ T, p350_S nu tau.1 M1 L u * p350_S tau.1 mu M2 L v := by
  classical
  unfold p350_S
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun P : p350_Pat nu mu (M1+M2) L => p350_rowPart P M1)
    (fun P _ => hT P)]
  refine Finset.sum_congr rfl (fun tau _ => ?_)
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hrow : ∀ P : p350_Pat nu mu (M1+M2) L,
      P ∈ Finset.univ.filter (fun P : p350_Pat nu mu (M1+M2) L => p350_rowPart P M1 = tau) →
        P.1 M1 = tau.1 :=
    fun P hP => congrArg Subtype.val (Finset.mem_filter.mp hP).2
  refine Finset.sum_bij'
    (fun P hP => ((⟨p350_left M1 P.1, p350_left_isPat P.2 tau.1 (hrow P hP)⟩ : p350_Pat nu tau.1 M1 L),
      (⟨p350_right M1 P.1, p350_right_isPat P.2 tau.1 (hrow P hP)⟩ : p350_Pat tau.1 mu M2 L)))
    (fun x _ => (⟨p350_glue M1 x.1.1 x.2.1, p350_glue_isPat x.1.2 x.2.2⟩ : p350_Pat nu mu (M1+M2) L))
    ?_ ?_ ?_ ?_ ?_
  · intro P hP
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  · intro x _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact Subtype.ext (p350_glue_row x.1.2 x.2.1)
  · intro P hP
    exact Subtype.ext (p350_glue_left_right M1 P.1)
  · intro x _
    exact Prod.ext (Subtype.ext (p350_left_glue x.1.2 x.2.1)) (Subtype.ext (p350_right_glue x.1.2 x.2.2))
  · intro P hP
    exact p350_split_prod M1 M2 L P.1 u v

/-! ## M6: bridge between the statement's `LR` and patterns -/

theorem p350_mem_cells (a c : OMA.S_mo_87328.Part) (p : ℕ × ℕ) :
    p ∈ OMA.S_mo_87328.cells a c ↔ a.1 p.1 ≤ p.2 ∧ p.2 < c.1 p.1 := by
  show (p.2 < c.val p.1 ∧ ¬ (p.2 < a.val p.1)) ↔ _
  rw [not_lt]
  exact and_comm

theorem p350_cell_row (a c : OMA.S_mo_87328.Part) (L : ℕ) (hL : ∀ i, L ≤ i → c.1 i = 0)
    (p : ℕ × ℕ) (hp : p ∈ OMA.S_mo_87328.cells a c) : p.1 < L := by
  by_contra h
  have h1 := ((p350_mem_cells a c p).mp hp).2
  rw [hL p.1 (by omega)] at h1
  omega

/-- counting cells with a property, row by row -/
theorem p350_cnt (a c : OMA.S_mo_87328.Part) (L : ℕ) (hL : ∀ i, L ≤ i → c.1 i = 0)
    (q : ℕ × ℕ → Prop) [DecidablePred q] :
    Nat.card {x : OMA.S_mo_87328.cells a c // q x.1}
      = ∑ i ∈ Finset.range L, ((Finset.Ico (a.1 i) (c.1 i)).filter (fun col => q (i, col))).card := by
  rw [← Finset.card_sigma, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr ?_
  exact
    { toFun := fun x => ⟨⟨x.1.1.1, x.1.1.2⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (p350_cell_row a c L hL x.1.1 x.1.2),
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ((p350_mem_cells a c x.1.1).mp x.1.2), x.2⟩⟩⟩
      invFun := fun s => ⟨⟨(s.1.1, s.1.2), (p350_mem_cells a c (s.1.1, s.1.2)).mpr
          (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp s.2).2).1)⟩,
        (Finset.mem_filter.mp (Finset.mem_sigma.mp s.2).2).2⟩
      left_inv := fun x => rfl
      right_inv := fun s => rfl }

/-- `E` (entries) and `P` (pattern) describe the same filling of the skew shape `c/a` -/
structure p350_Rel (a c : ℕ → ℕ) (E P : ℕ → ℕ → ℕ) : Prop where
  lo : ∀ j i, a i ≤ P j i
  hi : ∀ j i, P j i ≤ c i
  mono : ∀ j i, P j i ≤ P (j+1) i
  row : ∀ i col, a i ≤ col → col < c i → ∀ j, (E i col < j ↔ col < P j i)

theorem p350_rel_filter {a c : ℕ → ℕ} {E P : ℕ → ℕ → ℕ} (h : p350_Rel a c E P) (i k : ℕ)
    (p : ℕ → Prop) [DecidablePred p] (hp : ∀ col, p col ↔ E i col = k) :
    (Finset.Ico (a i) (c i)).filter p = Finset.Ico (P k i) (P (k+1) i) := by
  ext col
  simp only [Finset.mem_filter, Finset.mem_Ico, hp]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have r1 := (h.row i col h1 h2 (k+1)).mp (by omega)
    have r2 := h.row i col h1 h2 k
    refine ⟨?_, r1⟩
    by_contra hc
    have r3 := r2.mpr (by omega)
    omega
  · rintro ⟨h1, h2⟩
    have l1 := h.lo k i
    have l2 := h.hi (k+1) i
    have c1 : a i ≤ col := by omega
    have c2 : col < c i := by omega
    refine ⟨⟨c1, c2⟩, ?_⟩
    have r1 := (h.row i col c1 c2 (k+1)).mpr h2
    have r2 := h.row i col c1 c2 k
    by_contra hne
    have r3 : E i col < k := by omega
    have r4 := r2.mp r3
    omega

theorem p350_rel_filter_ge {a c : ℕ → ℕ} {E P : ℕ → ℕ → ℕ} (h : p350_Rel a c E P) (i k ycol : ℕ)
    (p : ℕ → Prop) [DecidablePred p] (hp : ∀ col, p col ↔ (ycol ≤ col ∧ E i col = k)) :
    (Finset.Ico (a i) (c i)).filter p = Finset.Ico (max (P k i) ycol) (P (k+1) i) := by
  have key := fun col => Finset.ext_iff.mp
    (p350_rel_filter h i k (fun col => E i col = k) (fun _ => Iff.rfl)) col
  ext col
  have key2 := key col
  simp only [Finset.mem_filter, Finset.mem_Ico] at key2
  simp only [Finset.mem_filter, Finset.mem_Ico, hp]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 := key2.mp ⟨h1, h3⟩
    omega
  · rintro ⟨h1, h2⟩
    have h4 := key2.mpr ⟨by omega, h2⟩
    exact ⟨h4.1, by omega, h4.2⟩

theorem p350_rel_card {a c : ℕ → ℕ} {E P : ℕ → ℕ → ℕ} (h : p350_Rel a c E P) (i k : ℕ)
    (p : ℕ → Prop) (inst : DecidablePred p) (hp : ∀ col, p col ↔ E i col = k) :
    (@Finset.filter ℕ p inst (Finset.Ico (a i) (c i))).card = P (k+1) i - P k i := by
  rw [p350_rel_filter h i k p hp, Nat.card_Ico]

theorem p350_rel_card_ge {a c : ℕ → ℕ} {E P : ℕ → ℕ → ℕ} (h : p350_Rel a c E P) (i k ycol : ℕ)
    (p : ℕ → Prop) (inst : DecidablePred p) (hp : ∀ col, p col ↔ (ycol ≤ col ∧ E i col = k)) :
    (@Finset.filter ℕ p inst (Finset.Ico (a i) (c i))).card = P (k+1) i - max (P k i) ycol := by
  rw [p350_rel_filter_ge h i k ycol p hp, Nat.card_Ico]

/-- (C1a) number of cells with entry `k` -/
theorem p350_count_entry (a c : OMA.S_mo_87328.Part) (L : ℕ) (hL : ∀ i, L ≤ i → c.1 i = 0)
    {E P : ℕ → ℕ → ℕ} (h : p350_Rel a.1 c.1 E P) (k : ℕ) :
    Nat.card {x : OMA.S_mo_87328.cells a c // E x.1.1 x.1.2 = k}
      = p350_ps L (P (k+1)) - p350_ps L (P k) := by
  rw [p350_cnt a c L hL (fun p => E p.1 p.2 = k)]
  unfold p350_ps
  rw [← Finset.sum_tsub_distrib _ (fun i _ => h.mono k i)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact p350_rel_card h i k _ _ (fun _ => Iff.rfl)

/-- (C1b) number of cells before `y` with entry `k` -/
theorem p350_count_before (a c : OMA.S_mo_87328.Part) (L : ℕ) (hL : ∀ i, L ≤ i → c.1 i = 0)
    {E P : ℕ → ℕ → ℕ} (h : p350_Rel a.1 c.1 E P) (k : ℕ) (y : ℕ × ℕ) (hy : y.1 < L) :
    Nat.card {x : OMA.S_mo_87328.cells a c // OMA.S_mo_87328.before x.1 y ∧ E x.1.1 x.1.2 = k}
      = (p350_ps y.1 (P (k+1)) - p350_ps y.1 (P k)) + (P (k+1) y.1 - max (P k y.1) y.2) := by
  classical
  rw [p350_cnt a c L hL (fun p => OMA.S_mo_87328.before p y ∧ E p.1 p.2 = k)]
  have hsub : Finset.range (y.1 + 1) ⊆ Finset.range L := by
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega
  rw [← Finset.sum_subset hsub, Finset.sum_range_succ]
  · congr 1
    · unfold p350_ps
      rw [← Finset.sum_tsub_distrib _ (fun i _ => h.mono k i)]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' := Finset.mem_range.mp hi
      refine p350_rel_card h i k _ _ (fun col => ?_)
      exact ⟨fun hh => hh.2, fun hh => ⟨Or.inl hi', hh⟩⟩
    · refine p350_rel_card_ge h y.1 k y.2 _ _ (fun col => ?_)
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd h1 (lt_irrefl _)
        · exact ⟨h1.2, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr ⟨rfl, h1⟩, h2⟩
  · intro i _ hi
    rw [Finset.mem_range] at hi
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem (fun col hcol => ?_))
    have hq := (Finset.mem_filter.mp hcol).2
    rcases hq.1 with h1 | h1
    · exact hi (by have h2 : i < y.1 := h1; omega)
    · exact hi (by have h2 : i = y.1 := h1.1; omega)

theorem p350_rel_P0 {a c : ℕ → ℕ} {E P : ℕ → ℕ → ℕ} (h : p350_Rel a c E P) (i : ℕ) : P 0 i = a i := by
  have h1 := h.lo 0 i
  have h2 := h.hi 0 i
  by_contra hne
  have h3 := (h.row i (a i) le_rfl (by omega) 0).mpr (by omega)
  omega

theorem p350_rel_unique_E {a c : ℕ → ℕ} {E1 E2 P : ℕ → ℕ → ℕ} (h1 : p350_Rel a c E1 P)
    (h2 : p350_Rel a c E2 P) (i col : ℕ) (ha : a i ≤ col) (hc : col < c i) : E1 i col = E2 i col := by
  have r1 := h1.row i col ha hc
  have r2 := h2.row i col ha hc
  have s1 := (r2 (E1 i col + 1)).mpr ((r1 (E1 i col + 1)).mp (by omega))
  have s2 := (r1 (E2 i col + 1)).mpr ((r2 (E2 i col + 1)).mp (by omega))
  omega

theorem p350_rel_unique_P {a c : ℕ → ℕ} {E1 E2 P1 P2 : ℕ → ℕ → ℕ} (h1 : p350_Rel a c E1 P1)
    (h2 : p350_Rel a c E2 P2) (hE : ∀ i col, a i ≤ col → col < c i → E1 i col = E2 i col) :
    P1 = P2 := by
  funext j i
  have a1 := h1.lo j i
  have b1 := h1.hi j i
  have a2 := h2.lo j i
  have b2 := h2.hi j i
  rcases lt_trichotomy (P1 j i) (P2 j i) with hlt | heq | hgt
  · exfalso
    have r1 := h1.row i (P1 j i) a1 (by omega) j
    have r2 := h2.row i (P1 j i) a1 (by omega) j
    rw [hE i (P1 j i) a1 (by omega)] at r1
    have r3 := r1.mp (r2.mpr hlt)
    omega
  · exact heq
  · exfalso
    have r1 := h1.row i (P2 j i) a2 (by omega) j
    have r2 := h2.row i (P2 j i) a2 (by omega) j
    rw [hE i (P2 j i) a2 (by omega)] at r1
    have r3 := r2.mp (r1.mpr hgt)
    omega

theorem p350_rel_rows {a c : ℕ → ℕ} {E P : ℕ → ℕ → ℕ} (hR : p350_Rel a c E P) (i col col' : ℕ)
    (h1 : a i ≤ col) (h2 : col ≤ col') (h3 : col' < c i) : E i col ≤ E i col' := by
  have r1 := (hR.row i col' (by omega) h3 (E i col' + 1)).mp (by omega)
  have r2 := (hR.row i col h1 (by omega) (E i col' + 1)).mpr (by omega)
  omega

theorem p350_rel_cols {a c : ℕ → ℕ} {M L : ℕ} {E P : ℕ → ℕ → ℕ} (hP : p350_IsPat a c M L P)
    (hR : p350_Rel a c E P) (i i' col : ℕ) (hii : i < i') (h1 : a i ≤ col) (h2 : col < c i)
    (h3 : a i' ≤ col) (h4 : col < c i') : E i col < E i' col := by
  obtain ⟨i'', rfl⟩ : ∃ i'', i' = i'' + 1 := ⟨i' - 1, by omega⟩
  have r1 := (hR.row (i''+1) col h3 h4 (E (i''+1) col + 1)).mp (by omega)
  have r2 := (hP.hil (E (i''+1) col) i'').2
  have r3 := p350_row_anti hP (E (i''+1) col) (show i ≤ i'' by omega)
  exact (hR.row i col h1 h2 (E (i''+1) col)).mpr (by omega)

/-- a filling with strict columns and entries `< M` gives a pattern -/
theorem p350_rel_isPat {a c : ℕ → ℕ} (ha : Antitone a) (hc : Antitone c) {E P : ℕ → ℕ → ℕ}
    (hR : p350_Rel a c E P) (M L : ℕ)
    (hEM : ∀ i col, a i ≤ col → col < c i → E i col < M)
    (hcol : ∀ i col, a i ≤ col → col < c (i+1) → E i col < E (i+1) col)
    (hL : ∀ i, L ≤ i → c i = 0) : p350_IsPat a c M L P := by
  refine ⟨?_, ?_, ?_, hL⟩
  · funext i
    exact p350_rel_P0 hR i
  · intro j hj
    funext i
    have h1 := hR.lo j i
    have h2 := hR.hi j i
    by_contra hne
    have hlt : P j i < c i := by omega
    have h3 := hEM i (P j i) h1 hlt
    have h4 := (hR.row i (P j i) h1 hlt j).mp (by omega)
    omega
  · intro j i
    refine ⟨hR.mono j i, ?_⟩
    by_contra hcon
    have hlt : P j i < P (j+1) (i+1) := not_le.mp hcon
    have l1 := hR.lo j i
    have u1 := hR.hi (j+1) (i+1)
    have ha1 := ha (Nat.le_add_right i 1)
    have hc1 := hc (Nat.le_add_right i 1)
    have e1 := (hR.row (i+1) (P j i) (by omega) (by omega) (j+1)).mpr hlt
    have e2 := hR.row i (P j i) l1 (by omega) j
    have e3 := hcol i (P j i) l1 (by omega)
    have e4 : ¬ (E i (P j i) < j) := fun hh => by
      have e5 := e2.mp hh
      omega
    omega

theorem p350_rel_yam_cell (a c : OMA.S_mo_87328.Part) (L : ℕ) (hL : ∀ i, L ≤ i → c.1 i = 0)
    {E P : ℕ → ℕ → ℕ} (hR : p350_Rel a.1 c.1 E P)
    (hbal : ∀ (y : OMA.S_mo_87328.cells a c) (k : ℕ),
      Nat.card {x : OMA.S_mo_87328.cells a c // OMA.S_mo_87328.before x.1 y.1 ∧ E x.1.1 x.1.2 = k+1}
        ≤ Nat.card {x : OMA.S_mo_87328.cells a c // OMA.S_mo_87328.before x.1 y.1 ∧ E x.1.1 x.1.2 = k})
    (k r : ℕ) (hrow : P (k+1) r < P (k+1+1) r) : ¬ p350_V p350_z P k r := by
  have l1 := hR.lo (k+1) r
  have u1 := hR.hi (k+1+1) r
  have hcell : (r, P (k+1) r) ∈ OMA.S_mo_87328.cells a c :=
    (p350_mem_cells a c (r, P (k+1) r)).mpr ⟨l1, (show P (k+1) r < c.1 r by omega)⟩
  have hr : r < L := p350_cell_row a c L hL (r, P (k+1) r) hcell
  have h1 := p350_count_before a c L hL hR (k+1) (r, P (k+1) r) hr
  have h2 := p350_count_before a c L hL hR k (r, P (k+1) r) hr
  have hb : Nat.card {x : OMA.S_mo_87328.cells a c //
        OMA.S_mo_87328.before x.1 (r, P (k+1) r) ∧ E x.1.1 x.1.2 = k+1}
      ≤ Nat.card {x : OMA.S_mo_87328.cells a c //
        OMA.S_mo_87328.before x.1 (r, P (k+1) r) ∧ E x.1.1 x.1.2 = k} :=
    hbal ⟨(r, P (k+1) r), hcell⟩ k
  rw [h1, h2] at hb
  dsimp only at hb
  have m1 := p350_ps_le r (P k) (P (k+1)) (fun i => hR.mono k i)
  have m2 := p350_ps_le r (P (k+1)) (P (k+1+1)) (fun i => hR.mono (k+1) i)
  have m3 := hR.mono k r
  intro hV
  unfold p350_V at hV
  rw [p350_z_apply, p350_z_apply, p350_ps_succ r (P (k+1)), p350_ps_succ r (P (k+1+1))] at hV
  omega

theorem p350_rel_yam (a c : OMA.S_mo_87328.Part) (L : ℕ) (hL : ∀ i, L ≤ i → c.1 i = 0)
    {E P : ℕ → ℕ → ℕ} (hR : p350_Rel a.1 c.1 E P)
    (hbal : ∀ (y : OMA.S_mo_87328.cells a c) (k : ℕ),
      Nat.card {x : OMA.S_mo_87328.cells a c // OMA.S_mo_87328.before x.1 y.1 ∧ E x.1.1 x.1.2 = k+1}
        ≤ Nat.card {x : OMA.S_mo_87328.cells a c // OMA.S_mo_87328.before x.1 y.1 ∧ E x.1.1 x.1.2 = k}) :
    p350_Yam p350_z P := by
  intro k r
  induction r with
  | zero =>
    by_cases hrow : P (k+1) 0 < P (k+1+1) 0
    · exact p350_rel_yam_cell a c L hL hR hbal k 0 hrow
    · intro hV
      unfold p350_V at hV
      rw [p350_z_apply, p350_z_apply, p350_ps_succ 0 (P (k+1)), p350_ps_succ 0 (P (k+1+1))] at hV
      simp only [p350_ps_zero] at hV
      omega
  | succ r ih =>
    by_cases hrow : P (k+1) (r+1) < P (k+1+1) (r+1)
    · exact p350_rel_yam_cell a c L hL hR hbal k (r+1) hrow
    · intro hV
      apply ih
      unfold p350_V at hV ⊢
      rw [p350_z_apply, p350_z_apply] at hV ⊢
      rw [p350_ps_succ (r+1) (P (k+1)), p350_ps_succ (r+1) (P (k+1+1)), p350_ps_succ r (P (k+1)),
        p350_ps_succ r (P k)] at hV
      rw [p350_ps_succ r (P (k+1))]
      have m3 := hR.mono k r
      omega

theorem p350_rel_ballot (a c : OMA.S_mo_87328.Part) (L : ℕ) (hL : ∀ i, L ≤ i → c.1 i = 0)
    {E P : ℕ → ℕ → ℕ} (hR : p350_Rel a.1 c.1 E P) (hY : p350_Yam p350_z P)
    (y : OMA.S_mo_87328.cells a c) (k : ℕ) :
    Nat.card {x : OMA.S_mo_87328.cells a c // OMA.S_mo_87328.before x.1 y.1 ∧ E x.1.1 x.1.2 = k+1}
      ≤ Nat.card {x : OMA.S_mo_87328.cells a c // OMA.S_mo_87328.before x.1 y.1 ∧ E x.1.1 x.1.2 = k} := by
  have hr : y.1.1 < L := p350_cell_row a c L hL y.1 y.2
  rw [p350_count_before a c L hL hR (k+1) y.1 hr, p350_count_before a c L hL hR k y.1 hr]
  have hV := hY k y.1.1
  unfold p350_V at hV
  rw [p350_z_apply, p350_z_apply, p350_ps_succ y.1.1 (P (k+1)), p350_ps_succ y.1.1 (P (k+1+1))] at hV
  have m1 := p350_ps_le y.1.1 (P k) (P (k+1)) (fun i => hR.mono k i)
  have m2 := p350_ps_le y.1.1 (P (k+1)) (P (k+1+1)) (fun i => hR.mono (k+1) i)
  have m3 := hR.mono k y.1.1
  have m4 := hR.mono (k+1) y.1.1
  omega

/-! ### from an `LR` tableau to a pattern -/

open Classical in
/-- total entry function of an `LR` tableau -/
noncomputable def p350_E {a b c : OMA.S_mo_87328.Part} (T : OMA.S_mo_87328.LR a b c) : ℕ → ℕ → ℕ :=
  fun i col => if h : (i, col) ∈ OMA.S_mo_87328.cells a c then T.entry ⟨(i, col), h⟩ else 0

theorem p350_E_spec {a b c : OMA.S_mo_87328.Part} (T : OMA.S_mo_87328.LR a b c)
    (x : OMA.S_mo_87328.cells a c) : T.entry x = p350_E T x.1.1 x.1.2 := by
  have h : p350_E T x.1.1 x.1.2 = T.entry ⟨(x.1.1, x.1.2), x.2⟩ := dif_pos x.2
  exact h.symm

theorem p350_PT_ex (a c : ℕ → ℕ) (E : ℕ → ℕ → ℕ) (j i : ℕ) :
    ∃ col, a i ≤ col ∧ (c i ≤ col ∨ j ≤ E i col) :=
  ⟨max (a i) (c i), le_max_left _ _, Or.inl (le_max_right _ _)⟩

open Classical in
/-- the pattern of a filling: `P j i` = first column of row `i` with an entry `≥ j` (or the end of the row) -/
noncomputable def p350_PT (a c : ℕ → ℕ) (E : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ :=
  fun j i => Nat.find (p350_PT_ex a c E j i)

open Classical in
theorem p350_PT_spec (a c : ℕ → ℕ) (E : ℕ → ℕ → ℕ) (j i : ℕ) :
    a i ≤ p350_PT a c E j i ∧ (c i ≤ p350_PT a c E j i ∨ j ≤ E i (p350_PT a c E j i)) :=
  Nat.find_spec (p350_PT_ex a c E j i)

open Classical in
theorem p350_PT_min (a c : ℕ → ℕ) (E : ℕ → ℕ → ℕ) (j i col : ℕ)
    (h : a i ≤ col ∧ (c i ≤ col ∨ j ≤ E i col)) : p350_PT a c E j i ≤ col :=
  Nat.find_min' (p350_PT_ex a c E j i) h

theorem p350_rel_of_E (a c : ℕ → ℕ) (E : ℕ → ℕ → ℕ) (hfit : ∀ i, a i ≤ c i)
    (hrow : ∀ i col col', a i ≤ col → col ≤ col' → col' < c i → E i col ≤ E i col') :
    p350_Rel a c E (p350_PT a c E) := by
  refine ⟨fun j i => (p350_PT_spec a c E j i).1, fun j i => ?_, fun j i => ?_,
    fun i col h1 h2 j => ?_⟩
  · exact p350_PT_min a c E j i (c i) ⟨hfit i, Or.inl le_rfl⟩
  · have hs := p350_PT_spec a c E (j+1) i
    refine p350_PT_min a c E j i _ ⟨hs.1, ?_⟩
    rcases hs.2 with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  · have hs := p350_PT_spec a c E j i
    constructor
    · intro hE
      by_contra hcon
      have hp : p350_PT a c E j i ≤ col := not_lt.mp hcon
      rcases hs.2 with h | h
      · omega
      · have h3 := hrow i _ col hs.1 hp h2
        omega
    · intro hlt
      by_contra hcon
      have h3 := p350_PT_min a c E j i col ⟨h1, Or.inr (not_lt.mp hcon)⟩
      omega

theorem p350_T_rel {a b c : OMA.S_mo_87328.Part} (T : OMA.S_mo_87328.LR a b c) :
    p350_Rel a.1 c.1 (p350_E T) (p350_PT a.1 c.1 (p350_E T)) := by
  refine p350_rel_of_E a.1 c.1 (p350_E T) T.fits (fun i col col' h1 h2 h3 => ?_)
  have hx : (i, col) ∈ OMA.S_mo_87328.cells a c :=
    (p350_mem_cells a c (i, col)).mpr ⟨h1, (show col < c.1 i by omega)⟩
  have hy : (i, col') ∈ OMA.S_mo_87328.cells a c :=
    (p350_mem_cells a c (i, col')).mpr ⟨(show a.1 i ≤ col' by omega), h3⟩
  have h4 := T.rows ⟨(i, col), hx⟩ ⟨(i, col'), hy⟩ rfl h2
  rw [p350_E_spec T, p350_E_spec T] at h4
  exact h4

theorem p350_cells_finite (a c : OMA.S_mo_87328.Part) : Finite (OMA.S_mo_87328.cells a c) := by
  obtain ⟨L, hL⟩ := c.2.2
  have hsub : OMA.S_mo_87328.cells a c ⊆
      ((Finset.range L ×ˢ Finset.range (c.1 0) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p hp
    have h1 := (p350_mem_cells a c p).mp hp
    have h2 := p350_cell_row a c L (fun i hi => hL i hi) p hp
    have h3 := c.2.1 (Nat.zero_le p.1)
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨h2, by omega⟩
  exact Set.finite_coe_iff.mpr ((Finset.finite_toSet _).subset hsub)

theorem p350_T_entry_lt {a b c : OMA.S_mo_87328.Part} (T : OMA.S_mo_87328.LR a b c) (M : ℕ)
    (hb : ∀ k, M ≤ k → b.1 k = 0) (x : OMA.S_mo_87328.cells a c) : T.entry x < M := by
  by_contra hcon
  have h1 := T.content (T.entry x)
  rw [hb _ (not_lt.mp hcon)] at h1
  have := p350_cells_finite a c
  have : Nonempty {y : OMA.S_mo_87328.cells a c // T.entry y = T.entry x} := ⟨⟨x, rfl⟩⟩
  have h2 := Nat.card_pos (α := {y : OMA.S_mo_87328.cells a c // T.entry y = T.entry x})
  omega

theorem p350_T_content {a b c : OMA.S_mo_87328.Part} (T : OMA.S_mo_87328.LR a b c) (L : ℕ)
    (hL : ∀ i, L ≤ i → c.1 i = 0) (k : ℕ) :
    p350_ps L (p350_PT a.1 c.1 (p350_E T) (k+1)) - p350_ps L (p350_PT a.1 c.1 (p350_E T) k) = b.1 k := by
  rw [← p350_count_entry a c L hL (p350_T_rel T) k, ← T.content k]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => by rw [p350_E_spec T x]))

theorem p350_T_isPat {a b c : OMA.S_mo_87328.Part} (T : OMA.S_mo_87328.LR a b c) (M L : ℕ)
    (hb : ∀ k, M ≤ k → b.1 k = 0) (hL : ∀ i, L ≤ i → c.1 i = 0) :
    p350_IsPat a.1 c.1 M L (p350_PT a.1 c.1 (p350_E T)) := by
  refine p350_rel_isPat a.2.1 c.2.1 (p350_T_rel T) M L (fun i col h1 h2 => ?_)
    (fun i col h1 h2 => ?_) hL
  · have hx : (i, col) ∈ OMA.S_mo_87328.cells a c := (p350_mem_cells a c (i, col)).mpr ⟨h1, h2⟩
    have h3 := p350_T_entry_lt T M hb ⟨(i, col), hx⟩
    rw [p350_E_spec T] at h3
    exact h3
  · have ha1 := a.2.1 (Nat.le_add_right i 1)
    have hc1 := c.2.1 (Nat.le_add_right i 1)
    have hx : (i, col) ∈ OMA.S_mo_87328.cells a c :=
      (p350_mem_cells a c (i, col)).mpr ⟨h1, (show col < c.1 i by omega)⟩
    have hy : (i+1, col) ∈ OMA.S_mo_87328.cells a c :=
      (p350_mem_cells a c (i+1, col)).mpr ⟨(show a.1 (i+1) ≤ col by omega), h2⟩
    have h3 := T.cols ⟨(i, col), hx⟩ ⟨(i+1, col), hy⟩ rfl (Nat.lt_succ_self i)
    rw [p350_E_spec T, p350_E_spec T] at h3
    exact h3

theorem p350_T_yam {a b c : OMA.S_mo_87328.Part} (T : OMA.S_mo_87328.LR a b c) (L : ℕ)
    (hL : ∀ i, L ≤ i → c.1 i = 0) : p350_Yam p350_z (p350_PT a.1 c.1 (p350_E T)) := by
  refine p350_rel_yam a c L hL (p350_T_rel T) (fun y k => ?_)
  have e1 := Nat.card_congr (Equiv.subtypeEquivRight
    (p := fun x : OMA.S_mo_87328.cells a c => OMA.S_mo_87328.before x.1 y.1 ∧ p350_E T x.1.1 x.1.2 = k+1)
    (q := fun x : OMA.S_mo_87328.cells a c => OMA.S_mo_87328.before x.1 y.1 ∧ T.entry x = k+1)
    (fun x => by rw [p350_E_spec T x]))
  have e2 := Nat.card_congr (Equiv.subtypeEquivRight
    (p := fun x : OMA.S_mo_87328.cells a c => OMA.S_mo_87328.before x.1 y.1 ∧ p350_E T x.1.1 x.1.2 = k)
    (q := fun x : OMA.S_mo_87328.cells a c => OMA.S_mo_87328.before x.1 y.1 ∧ T.entry x = k)
    (fun x => by rw [p350_E_spec T x]))
  rw [e1, e2]
  exact T.ballot y k

theorem p350_T_pi {a b c : OMA.S_mo_87328.Part} (T : OMA.S_mo_87328.LR a b c) (M L : ℕ)
    (hb : ∀ k, M ≤ k → b.1 k = 0) (hL : ∀ i, L ≤ i → c.1 i = 0) :
    p350_pi M L p350_z (p350_PT a.1 c.1 (p350_E T)) = b.1 := by
  funext k
  unfold p350_pi p350_wt
  by_cases hk : k < M
  · rw [if_pos hk, p350_z_apply, Nat.zero_add]
    exact p350_T_content T L hL k
  · rw [if_neg hk]
    exact (hb k (by omega)).symm

/-! ### from a pattern to an `LR` tableau -/

open Classical in
/-- entries of the filling given by a pattern: the least `j` with `col < P (j+1) i` -/
noncomputable def p350_EP (P : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ :=
  fun i col => if h : ∃ j, col < P (j+1) i then Nat.find h else 0

open Classical in
theorem p350_P_rel {a c : ℕ → ℕ} {M L : ℕ} {P : ℕ → ℕ → ℕ} (h : p350_IsPat a c M L P) :
    p350_Rel a c (p350_EP P) P := by
  refine ⟨fun j i => ?_, fun j i => p350_pat_le_mu h j i, fun j i => (h.hil j i).1,
    fun i col h1 h2 j => ?_⟩
  · have h3 := p350_pat_le h (Nat.zero_le j) i
    rw [h.h0] at h3
    exact h3
  · have hex : ∃ j, col < P (j+1) i := ⟨M, by rw [h.hM (M+1) (by omega)]; exact h2⟩
    have e : p350_EP P i col = Nat.find hex := dif_pos hex
    rw [e]
    constructor
    · intro hlt
      have hs := Nat.find_spec hex
      exact lt_of_lt_of_le hs (p350_pat_le h (by omega) i)
    · intro hlt
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        rw [h.h0] at hlt
        omega
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        exact Nat.lt_succ_of_le (Nat.find_min' hex hlt)

/-- the `LR` tableau of a Yamanouchi pattern -/
noncomputable def p350_toLR (a b c : OMA.S_mo_87328.Part) (M L : ℕ) (P : ℕ → ℕ → ℕ)
    (hP : p350_IsPat a.1 c.1 M L P) (hY : p350_Yam p350_z P)
    (hpi : p350_pi M L p350_z P = b.1) : OMA.S_mo_87328.LR a b c :=
  { fits := fun i => by
      have h3 := p350_pat_le_mu hP 0 i
      rw [hP.h0] at h3
      exact h3
    entry := fun x => p350_EP P x.1.1 x.1.2
    content := fun k => by
      rw [p350_count_entry a c L hP.hL (p350_P_rel hP) k]
      have h3 := congrFun hpi k
      unfold p350_pi p350_wt at h3
      by_cases hk : k < M
      · rw [if_pos hk, p350_z_apply, Nat.zero_add] at h3
        exact h3
      · rw [if_neg hk] at h3
        rw [hP.hM (k+1) (by omega), hP.hM k (by omega), Nat.sub_self]
        exact h3
    rows := fun x y hxy hle => by
      have hx := (p350_mem_cells a c x.1).mp x.2
      have hy := (p350_mem_cells a c y.1).mp y.2
      rw [← hxy] at hy
      show p350_EP P x.1.1 x.1.2 ≤ p350_EP P y.1.1 y.1.2
      rw [← hxy]
      exact p350_rel_rows (p350_P_rel hP) x.1.1 x.1.2 y.1.2 hx.1 hle hy.2
    cols := fun x y hxy hlt => by
      have hx := (p350_mem_cells a c x.1).mp x.2
      have hy := (p350_mem_cells a c y.1).mp y.2
      rw [← hxy] at hy
      show p350_EP P x.1.1 x.1.2 < p350_EP P y.1.1 y.1.2
      rw [← hxy]
      exact p350_rel_cols hP (p350_P_rel hP) x.1.1 y.1.1 x.1.2 hlt hx.1 hx.2 hy.1 hy.2
    ballot := fun y k => p350_rel_ballot a c L hP.hL (p350_P_rel hP) hY y k }

theorem p350_LR_ext {a b c : OMA.S_mo_87328.Part} (T T' : OMA.S_mo_87328.LR a b c)
    (h : T.entry = T'.entry) : T = T' := by
  cases T
  cases T'
  dsimp only at h
  subst h
  rfl

/-- (B1) as an equivalence -/
noncomputable def p350_bridge (a b c : OMA.S_mo_87328.Part) (M L : ℕ)
    (hb : ∀ k, M ≤ k → b.1 k = 0) (hL : ∀ i, L ≤ i → c.1 i = 0) :
    OMA.S_mo_87328.LR a b c ≃
      {P : p350_Pat a.1 c.1 M L // p350_Yam p350_z P.1 ∧ p350_pi M L p350_z P.1 = b.1} :=
  { toFun := fun T => ⟨⟨p350_PT a.1 c.1 (p350_E T), p350_T_isPat T M L hb hL⟩,
      p350_T_yam T L hL, p350_T_pi T M L hb hL⟩
    invFun := fun Q => p350_toLR a b c M L Q.1.1 Q.1.2 Q.2.1 Q.2.2
    left_inv := fun T => by
      apply p350_LR_ext
      funext x
      have hx := (p350_mem_cells a c x.1).mp x.2
      rw [p350_E_spec T x]
      exact p350_rel_unique_E (p350_P_rel (p350_T_isPat T M L hb hL)) (p350_T_rel T)
        x.1.1 x.1.2 hx.1 hx.2
    right_inv := fun Q => by
      apply Subtype.ext
      apply Subtype.ext
      refine p350_rel_unique_P (p350_T_rel (p350_toLR a b c M L Q.1.1 Q.1.2 Q.2.1 Q.2.2))
        (p350_P_rel Q.1.2) (fun i col h1 h2 => ?_)
      have hx : (i, col) ∈ OMA.S_mo_87328.cells a c := (p350_mem_cells a c (i, col)).mpr ⟨h1, h2⟩
      exact (p350_E_spec (p350_toLR a b c M L Q.1.1 Q.1.2 Q.2.1 Q.2.2) ⟨(i, col), hx⟩).symm }

open Classical in
/-- (B1) -/
theorem p350_B1 (a b c : OMA.S_mo_87328.Part) (M L : ℕ)
    (hb : ∀ k, M ≤ k → b.1 k = 0) (hL : ∀ i, L ≤ i → c.1 i = 0) :
    Nat.card (OMA.S_mo_87328.LR a b c) = p350_G p350_z a.1 c.1 M L b.1 := by
  rw [Nat.card_congr (p350_bridge a b c M L hb hL), Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

theorem p350_LR_finite (a b c : OMA.S_mo_87328.Part) : Finite (OMA.S_mo_87328.LR a b c) := by
  obtain ⟨M, hM⟩ := b.2.2
  obtain ⟨L, hL⟩ := c.2.2
  exact Finite.of_equiv _ (p350_bridge a b c M L (fun k hk => hM k hk) (fun i hi => hL i hi)).symm

/-- (B3) sizes -/
theorem p350_LR_size {a b c : OMA.S_mo_87328.Part} (T : OMA.S_mo_87328.LR a b c) (M L : ℕ)
    (hb : ∀ k, M ≤ k → b.1 k = 0) (hL : ∀ i, L ≤ i → c.1 i = 0) :
    p350_ps M b.1 + p350_ps L a.1 = p350_ps L c.1 := by
  have h1 := p350_pi_ps M L p350_z (p350_PT a.1 c.1 (p350_E T))
  rw [p350_T_pi T M L hb hL, p350_wt_sum (p350_T_isPat T M L hb hL), p350_ps_z] at h1
  have h2 := p350_ps_le L a.1 c.1 T.fits
  omega

/-! ### transposition (companion pattern) -/

/-- difference array: `D P i j` = number of entries `j` in rows `< i` -/
def p350_D (P : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ := fun i j => p350_ps i (P (j+1)) - p350_ps i (P j)

def p350_sh (k : ℕ → ℕ) (Q : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ := fun j i => k i + p350_D Q j i

theorem p350_D_succ (P : ℕ → ℕ → ℕ) (hm : ∀ j i, P j i ≤ P (j+1) i) (i j : ℕ) :
    p350_D P (i+1) j = p350_D P i j + (P (j+1) i - P j i) := by
  unfold p350_D
  rw [p350_ps_succ, p350_ps_succ]
  have h1 := p350_ps_le i (P j) (P (j+1)) (fun i' => hm j i')
  have h2 := hm j i
  omega

theorem p350_D_mono (P : ℕ → ℕ → ℕ) (hm : ∀ j i, P j i ≤ P (j+1) i) (i j : ℕ) :
    p350_D P i j ≤ p350_D P (i+1) j := by
  rw [p350_D_succ P hm]
  omega

theorem p350_D_key (P : ℕ → ℕ → ℕ) (hm : ∀ j i, P j i ≤ P (j+1) i) (i j : ℕ) :
    p350_ps j (p350_D P (i+1)) + P 0 i = p350_ps j (p350_D P i) + P j i := by
  induction j with
  | zero => rw [p350_ps_zero, p350_ps_zero]
  | succ j ih =>
    rw [p350_ps_succ, p350_ps_succ, p350_D_succ P hm i j]
    have h2 := hm j i
    omega

theorem p350_sh_ps (k : ℕ → ℕ) (Q : ℕ → ℕ → ℕ) (n j : ℕ) :
    p350_ps n (p350_sh k Q j) = p350_ps n k + p350_ps n (p350_D Q j) :=
  Finset.sum_add_distrib

theorem p350_D_isPat {k r l : ℕ → ℕ} {L M : ℕ} {P : ℕ → ℕ → ℕ} (hP : p350_IsPat k r L M P)
    (hY : p350_Yam p350_z P) (hpi : p350_pi L M p350_z P = l) :
    p350_IsPat p350_z l M L (p350_D P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext j
    show p350_ps 0 (P (j+1)) - p350_ps 0 (P j) = 0
    rw [p350_ps_zero, p350_ps_zero]
  · intro i hi
    funext j
    show p350_ps i (P (j+1)) - p350_ps i (P j) = l j
    rw [p350_ps_zero_beyond M (P (j+1)) (fun i' hi' => p350_pat_zero hP (j+1) i' hi') i hi,
      p350_ps_zero_beyond M (P j) (fun i' hi' => p350_pat_zero hP j i' hi') i hi]
    have h3 := congrFun hpi j
    unfold p350_pi p350_wt at h3
    by_cases hj : j < L
    · rw [if_pos hj, p350_z_apply, Nat.zero_add] at h3
      exact h3
    · rw [if_neg hj] at h3
      rw [hP.hM (j+1) (by omega), hP.hM j (by omega), Nat.sub_self]
      exact h3
  · intro i j
    refine ⟨p350_D_mono P (fun j i => (hP.hil j i).1) i j, ?_⟩
    show p350_ps (i+1) (P (j+1+1)) - p350_ps (i+1) (P (j+1)) ≤ p350_ps i (P (j+1)) - p350_ps i (P j)
    have hV := hY j i
    unfold p350_V at hV
    rw [p350_z_apply, p350_z_apply] at hV
    have m1 := p350_ps_le (i+1) (P (j+1)) (P (j+1+1)) (fun i' => (hP.hil (j+1) i').1)
    have m2 := p350_ps_le i (P j) (P (j+1)) (fun i' => (hP.hil j i').1)
    omega
  · intro j hj
    have h3 := congrFun hpi j
    unfold p350_pi at h3
    rw [if_neg (by omega)] at h3
    exact h3.symm

theorem p350_D_yam {k r : ℕ → ℕ} {L M : ℕ} {P : ℕ → ℕ → ℕ} (hP : p350_IsPat k r L M P) :
    p350_Yam k (p350_D P) := by
  intro i r' hV
  unfold p350_V at hV
  have e1 := p350_D_key P (fun j i => (hP.hil j i).1) (i+1) (r'+1)
  have e2 := p350_D_key P (fun j i => (hP.hil j i).1) i r'
  rw [hP.h0] at e1 e2
  have h3 := (hP.hil r' i).2
  omega

theorem p350_D_pi {k r : ℕ → ℕ} {L M : ℕ} {P : ℕ → ℕ → ℕ} (hP : p350_IsPat k r L M P) :
    p350_pi M L k (p350_D P) = r := by
  funext i
  unfold p350_pi p350_wt
  by_cases hi : i < M
  · rw [if_pos hi]
    have e := p350_D_key P (fun j i => (hP.hil j i).1) i L
    rw [hP.h0, hP.hM L le_rfl] at e
    have h4 := p350_pat_le_mu hP 0 i
    rw [hP.h0] at h4
    omega
  · rw [if_neg hi]
    exact (hP.hL i (by omega)).symm

theorem p350_sh_isPat {k r l : ℕ → ℕ} {L M : ℕ} {Q : ℕ → ℕ → ℕ} (hQ : p350_IsPat p350_z l M L Q)
    (hY : p350_Yam k Q) (hpi : p350_pi M L k Q = r) (hk : ∀ i, M ≤ i → k i = 0) :
    p350_IsPat k r L M (p350_sh k Q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    show k i + (p350_ps 0 (Q (i+1)) - p350_ps 0 (Q i)) = k i
    rw [p350_ps_zero, p350_ps_zero, Nat.sub_self, Nat.add_zero]
  · intro j hj
    funext i
    show k i + (p350_ps j (Q (i+1)) - p350_ps j (Q i)) = r i
    rw [p350_ps_zero_beyond L (Q (i+1)) (fun i' hi' => p350_pat_zero hQ (i+1) i' hi') j hj,
      p350_ps_zero_beyond L (Q i) (fun i' hi' => p350_pat_zero hQ i i' hi') j hj]
    have h3 := congrFun hpi i
    unfold p350_pi p350_wt at h3
    by_cases hi : i < M
    · rw [if_pos hi] at h3
      exact h3
    · rw [if_neg hi] at h3
      rw [hQ.hM (i+1) (by omega), hQ.hM i (by omega), Nat.sub_self, hk i (by omega)]
      exact h3
  · intro j i
    refine ⟨Nat.add_le_add_left (p350_D_mono Q (fun j i => (hQ.hil j i).1) j i) (k i), ?_⟩
    show k (i+1) + (p350_ps (j+1) (Q (i+1+1)) - p350_ps (j+1) (Q (i+1)))
      ≤ k i + (p350_ps j (Q (i+1)) - p350_ps j (Q i))
    have hV := hY i j
    unfold p350_V at hV
    have m1 := p350_ps_le (j+1) (Q (i+1)) (Q (i+1+1)) (fun i' => (hQ.hil (i+1) i').1)
    have m2 := p350_ps_le j (Q i) (Q (i+1)) (fun i' => (hQ.hil i i').1)
    omega
  · intro i hi
    have h3 := congrFun hpi i
    unfold p350_pi at h3
    rw [if_neg (by omega)] at h3
    exact h3.symm

theorem p350_sh_yam {l : ℕ → ℕ} {L M : ℕ} {Q : ℕ → ℕ → ℕ} (hQ : p350_IsPat p350_z l M L Q)
    (k : ℕ → ℕ) : p350_Yam p350_z (p350_sh k Q) := by
  intro j i hV
  unfold p350_V at hV
  rw [p350_z_apply, p350_z_apply, p350_sh_ps, p350_sh_ps, p350_sh_ps, p350_sh_ps] at hV
  have e1 := p350_D_key Q (fun j i => (hQ.hil j i).1) (j+1) (i+1)
  have e2 := p350_D_key Q (fun j i => (hQ.hil j i).1) j i
  rw [hQ.h0, p350_z_apply] at e1 e2
  have h3 := (hQ.hil i j).2
  omega

theorem p350_sh_pi {l : ℕ → ℕ} {L M : ℕ} {Q : ℕ → ℕ → ℕ} (hQ : p350_IsPat p350_z l M L Q)
    (k : ℕ → ℕ) : p350_pi L M p350_z (p350_sh k Q) = l := by
  funext j
  unfold p350_pi p350_wt
  by_cases hj : j < L
  · rw [if_pos hj, p350_sh_ps, p350_sh_ps, p350_z_apply]
    have e := p350_D_key Q (fun j i => (hQ.hil j i).1) j M
    rw [hQ.h0, hQ.hM M le_rfl, p350_z_apply] at e
    omega
  · rw [if_neg hj]
    exact (hQ.hL j (by omega)).symm

theorem p350_D_sh {l : ℕ → ℕ} {L M : ℕ} {Q : ℕ → ℕ → ℕ} (hQ : p350_IsPat p350_z l M L Q)
    (k : ℕ → ℕ) : p350_D (p350_sh k Q) = Q := by
  funext i j
  show p350_ps i (p350_sh k Q (j+1)) - p350_ps i (p350_sh k Q j) = Q i j
  rw [p350_sh_ps, p350_sh_ps]
  have e := p350_D_key Q (fun j i => (hQ.hil j i).1) j i
  rw [hQ.h0, p350_z_apply] at e
  omega

theorem p350_sh_D {k r : ℕ → ℕ} {L M : ℕ} {P : ℕ → ℕ → ℕ} (hP : p350_IsPat k r L M P) :
    p350_sh k (p350_D P) = P := by
  funext j i
  show k i + (p350_ps j (p350_D P (i+1)) - p350_ps j (p350_D P i)) = P j i
  have e := p350_D_key P (fun j i => (hP.hil j i).1) i j
  rw [hP.h0] at e
  have h4 := p350_pat_le hP (Nat.zero_le j) i
  rw [hP.h0] at h4
  omega

open Classical in
/-- (TR) -/
theorem p350_TR (k r l : ℕ → ℕ) (M L : ℕ) (hk : ∀ i, M ≤ i → k i = 0) :
    p350_G p350_z k r L M l = p350_G k p350_z l M L r := by
  unfold p350_G
  refine Finset.card_bij'
    (fun P hP => ⟨p350_D P.1, p350_D_isPat P.2 (Finset.mem_filter.mp hP).2.1 (Finset.mem_filter.mp hP).2.2⟩)
    (fun Q hQ => ⟨p350_sh k Q.1,
      p350_sh_isPat Q.2 (Finset.mem_filter.mp hQ).2.1 (Finset.mem_filter.mp hQ).2.2 hk⟩)
    (fun P hP => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p350_D_yam P.2, p350_D_pi P.2⟩)
    (fun Q hQ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p350_sh_yam Q.2 k, p350_sh_pi Q.2 k⟩)
    (fun P hP => Subtype.ext (p350_sh_D P.2))
    (fun Q hQ => Subtype.ext (p350_D_sh Q.2 k))

/-- (B2) -/
theorem p350_B2 (k l r : OMA.S_mo_87328.Part) (M L : ℕ) (hk : ∀ i, M ≤ i → k.1 i = 0)
    (hr : ∀ i, M ≤ i → r.1 i = 0) (hl : ∀ i, L ≤ i → l.1 i = 0) :
    Nat.card (OMA.S_mo_87328.LR k l r) = p350_G k.1 p350_z l.1 M L r.1 := by
  rw [p350_B1 k l r L M hl hr, p350_TR k.1 r.1 l.1 M L hk]

/-! ## M7: final assembly -/

theorem p350_box_of_size2 (p : OMA.S_mo_87328.Part) (D N : ℕ) (hN : ∀ i, N ≤ i → p.1 i = 0)
    (hND : N ≤ D) (hsz : p350_ps N p.1 ≤ D) :
    p350_inBox D p ∧ p350_ps D p.1 = p350_ps N p.1 :=
  ⟨p350_box_of_size p D N hN hsz, p350_ps_zero_beyond N p.1 hN D hND⟩

theorem p350_exD (k l m n : OMA.S_mo_87328.Part) : ∃ D, p350_inBox D k ∧ p350_inBox D l ∧
    p350_inBox D m ∧ p350_inBox D n ∧
    p350_ps D k.1 + p350_ps D l.1 + p350_ps D m.1 + p350_ps D n.1 ≤ D := by
  obtain ⟨Nk, hNk⟩ := k.2.2
  obtain ⟨Nl, hNl⟩ := l.2.2
  obtain ⟨Nm, hNm⟩ := m.2.2
  obtain ⟨Nn, hNn⟩ := n.2.2
  obtain ⟨D, hD⟩ : ∃ D, D = Nk + Nl + Nm + Nn
      + (p350_ps Nk k.1 + p350_ps Nl l.1 + p350_ps Nm m.1 + p350_ps Nn n.1) := ⟨_, rfl⟩
  have e1 := p350_box_of_size2 k D Nk (fun i hi => hNk i hi) (by omega) (by omega)
  have e2 := p350_box_of_size2 l D Nl (fun i hi => hNl i hi) (by omega) (by omega)
  have e3 := p350_box_of_size2 m D Nm (fun i hi => hNm i hi) (by omega) (by omega)
  have e4 := p350_box_of_size2 n D Nn (fun i hi => hNn i hi) (by omega) (by omega)
  exact ⟨D, e1.1, e2.1, e3.1, e4.1, by omega⟩

/-- (B3), outer shape from inner shape and content -/
theorem p350_LR_box_c (a b c : OMA.S_mo_87328.Part) (D : ℕ) (ha : p350_inBox D a)
    (hb : p350_inBox D b) (hs : p350_ps D a.1 + p350_ps D b.1 ≤ D) (T : OMA.S_mo_87328.LR a b c) :
    p350_inBox D c ∧ p350_ps D c.1 = p350_ps D a.1 + p350_ps D b.1 := by
  obtain ⟨L0, hL0⟩ := c.2.2
  have hL : ∀ i, max L0 D ≤ i → c.1 i = 0 := fun i hi => hL0 i (le_trans (le_max_left _ _) hi)
  have h1 := p350_LR_size T D (max L0 D) hb.2 hL
  have h2 := p350_ps_zero_beyond D a.1 ha.2 (max L0 D) (le_max_right _ _)
  rw [h2] at h1
  have hc : p350_inBox D c := p350_box_of_size c D (max L0 D) hL (by omega)
  have h3 := p350_ps_zero_beyond D c.1 hc.2 (max L0 D) (le_max_right _ _)
  exact ⟨hc, by omega⟩

/-- (B3), inner shape and content from the outer shape -/
theorem p350_LR_box_ab (a b c : OMA.S_mo_87328.Part) (D : ℕ) (hc : p350_inBox D c)
    (hs : p350_ps D c.1 ≤ D) (T : OMA.S_mo_87328.LR a b c) :
    p350_inBox D a ∧ p350_inBox D b ∧ p350_ps D a.1 + p350_ps D b.1 = p350_ps D c.1 := by
  have ha : p350_inBox D a := ⟨fun i => (T.fits i).trans (hc.1 i), fun i hi => by
    have h1 := T.fits i
    have h2 := hc.2 i hi
    omega⟩
  obtain ⟨M0, hM0⟩ := b.2.2
  have h1 := p350_LR_size T M0 D (fun i hi => hM0 i hi) hc.2
  have hb : p350_inBox D b := p350_box_of_size b D M0 (fun i hi => hM0 i hi) (by omega)
  have h2 := p350_ps_zero_beyond D b.1 hb.2 (max M0 D) (le_max_right _ _)
  have h3 := p350_ps_zero_beyond M0 b.1 (fun i hi => hM0 i hi) (max M0 D) (le_max_left _ _)
  exact ⟨ha, hb, by omega⟩

/-- product rule with LR numbers -/
theorem p350_PRc {R : Type*} [CommRing R] (a b : OMA.S_mo_87328.Part) (M D : ℕ) (hDM : D ≤ M)
    (hM : M ≤ D + D) (ha : p350_inBox D a) (hb : p350_inBox D b)
    (hs : p350_ps D a.1 + p350_ps D b.1 ≤ D) (u : Fin M → R) :
    p350_S p350_z a.1 M (D+D) u * p350_S p350_z b.1 M (D+D) u
      = ∑ r ∈ p350_Box D, (Nat.card (OMA.S_mo_87328.LR a b r) : R) * p350_S p350_z r.1 M (D+D) u := by
  have h1 := p350_ps_zero_beyond D a.1 ha.2 M hDM
  have h2 := p350_ps_zero_beyond D b.1 hb.2 (D+D) (Nat.le_add_right D D)
  rw [p350_PRG a.1 p350_z b.1 M (D+D) D hM a.2.1 (fun i hi => ha.2 i (by omega)) (by omega) u]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hr' := (p350_mem_Box D r).mp hr
  rw [p350_B2 a b r M (D+D) (fun i hi => ha.2 i (by omega)) (fun i hi => hr'.2 i (by omega))
    (fun i hi => hb.2 i (by omega))]

/-- skew expansion with LR numbers -/
theorem p350_SKc {R : Type*} [CommRing R] (t r : OMA.S_mo_87328.Part) (M D : ℕ) (hDM : D ≤ M)
    (hM : M ≤ D + D) (hr : p350_inBox D r) (hs : p350_ps D r.1 ≤ D) (u : Fin M → R) :
    p350_S t.1 r.1 M (D+D) u
      = ∑ b ∈ p350_Box D, (Nat.card (OMA.S_mo_87328.LR t b r) : R) * p350_S p350_z b.1 M (D+D) u := by
  have h2 := p350_ps_zero_beyond D r.1 hr.2 (D+D) (Nat.le_add_right D D)
  rw [p350_SKG t.1 r.1 M (D+D) D hM (by omega) u]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  have hb' := (p350_mem_Box D b).mp hb
  rw [p350_B1 t b r M (D+D) (fun i hi => hb'.2 i (by omega)) (fun i hi => hr.2 i (by omega))]

theorem p350_SPc {R : Type*} [CommRing R] (r : OMA.S_mo_87328.Part) (D : ℕ) (hr : p350_inBox D r)
    (u v : Fin D → R) :
    p350_S p350_z r.1 (D+D) (D+D) (Fin.append u v)
      = ∑ t ∈ p350_Box D, p350_S p350_z t.1 D (D+D) u * p350_S t.1 r.1 D (D+D) v := by
  refine p350_split p350_z r.1 D D (D+D) (p350_Box D) (fun P => ?_) u v
  rw [p350_mem_Box]
  have h := fun i => p350_pat_le_mu P.2 D i
  exact ⟨fun i => (h i).trans (hr.1 i), fun i hi => by
    have h1 := h i
    rw [hr.2 i hi] at h1
    exact Nat.eq_zero_of_le_zero h1⟩

theorem p350_expand {R : Type*} [CommRing R] (r : OMA.S_mo_87328.Part) (D : ℕ) (hr : p350_inBox D r)
    (hs : p350_ps D r.1 ≤ D) (u v : Fin D → R) :
    p350_S p350_z r.1 (D+D) (D+D) (Fin.append u v)
      = ∑ t ∈ p350_Box D, ∑ b ∈ p350_Box D, (Nat.card (OMA.S_mo_87328.LR t b r) : R) *
          (p350_S p350_z t.1 D (D+D) u * p350_S p350_z b.1 D (D+D) v) := by
  rw [p350_SPc r D hr u v]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [p350_SKc t r D D le_rfl (Nat.le_add_right D D) hr hs v, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  ring

theorem p350_termA {R : Type*} [CommRing R] (k l r : OMA.S_mo_87328.Part) (D : ℕ)
    (hk : p350_inBox D k) (hl : p350_inBox D l) (hs : p350_ps D k.1 + p350_ps D l.1 ≤ D)
    (u v : Fin D → R) :
    (Nat.card (OMA.S_mo_87328.LR k l r) : R) * p350_S p350_z r.1 (D+D) (D+D) (Fin.append u v)
      = ∑ t ∈ p350_Box D, ∑ b ∈ p350_Box D,
          ((Nat.card (OMA.S_mo_87328.LR k l r) * Nat.card (OMA.S_mo_87328.LR t b r) : ℕ) : R) *
          (p350_S p350_z t.1 D (D+D) u * p350_S p350_z b.1 D (D+D) v) := by
  by_cases h0 : Nat.card (OMA.S_mo_87328.LR k l r) = 0
  · rw [h0, Nat.cast_zero, zero_mul]
    symm
    refine Finset.sum_eq_zero (fun t _ => Finset.sum_eq_zero (fun b _ => ?_))
    rw [Nat.zero_mul, Nat.cast_zero, zero_mul]
  · obtain ⟨T⟩ := (Nat.card_ne_zero.mp h0).1
    have hb := p350_LR_box_c k l r D hk hl hs T
    rw [p350_expand r D hb.1 (by omega) u v, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Nat.cast_mul, mul_assoc]

theorem p350_termB {R : Type*} [CommRing R] (k l : OMA.S_mo_87328.Part) (D : ℕ)
    (hk : p350_inBox D k) (hl : p350_inBox D l) (hs : p350_ps D k.1 + p350_ps D l.1 ≤ D)
    (u v : Fin D → R) (s1 s2 s3 s4 : OMA.S_mo_87328.Part) :
    ((Nat.card (OMA.S_mo_87328.LR s1 s2 k) : R) *
        (p350_S p350_z s1.1 D (D+D) u * p350_S p350_z s2.1 D (D+D) v)) *
      ((Nat.card (OMA.S_mo_87328.LR s3 s4 l) : R) *
        (p350_S p350_z s3.1 D (D+D) u * p350_S p350_z s4.1 D (D+D) v))
      = ∑ t ∈ p350_Box D, ∑ b ∈ p350_Box D,
          ((Nat.card (OMA.S_mo_87328.LR s1 s2 k) * Nat.card (OMA.S_mo_87328.LR s3 s4 l) *
            Nat.card (OMA.S_mo_87328.LR s1 s3 t) * Nat.card (OMA.S_mo_87328.LR s2 s4 b) : ℕ) : R) *
          (p350_S p350_z t.1 D (D+D) u * p350_S p350_z b.1 D (D+D) v) := by
  by_cases h0 : Nat.card (OMA.S_mo_87328.LR s1 s2 k) = 0
  · rw [h0, Nat.cast_zero, zero_mul, zero_mul]
    symm
    refine Finset.sum_eq_zero (fun t _ => Finset.sum_eq_zero (fun b _ => ?_))
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.cast_zero, zero_mul]
  by_cases h1 : Nat.card (OMA.S_mo_87328.LR s3 s4 l) = 0
  · rw [h1, Nat.cast_zero, zero_mul, mul_zero]
    symm
    refine Finset.sum_eq_zero (fun t _ => Finset.sum_eq_zero (fun b _ => ?_))
    rw [Nat.mul_zero, Nat.zero_mul, Nat.zero_mul, Nat.cast_zero, zero_mul]
  obtain ⟨T1⟩ := (Nat.card_ne_zero.mp h0).1
  obtain ⟨T2⟩ := (Nat.card_ne_zero.mp h1).1
  have b1 := p350_LR_box_ab s1 s2 k D hk (by omega) T1
  have b2 := p350_LR_box_ab s3 s4 l D hl (by omega) T2
  have e1 := p350_PRc s1 s3 D D le_rfl (Nat.le_add_right D D) b1.1 b2.1 (by omega) u
  have e2 := p350_PRc s2 s4 D D le_rfl (Nat.le_add_right D D) b1.2.1 b2.2.1 (by omega) v
  have e3 : ∀ (c1 c2 x1 y2 x3 y4 : R),
      (c1 * (x1 * y2)) * (c2 * (x3 * y4)) = c1 * c2 * ((x1 * x3) * (y2 * y4)) := by
    intros
    ring
  rw [e3, e1, e2, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  push_cast
  ring

theorem p350_algB {R ι κ : Type*} [CommRing R] (Q : Finset κ) (B : Finset ι) (c : κ → ι → ι → ℕ)
    (W : ι → ι → R) :
    ∑ s ∈ Q, ∑ t ∈ B, ∑ b ∈ B, ((c s t b : ℕ) : R) * W t b
      = ∑ t ∈ B, ∑ b ∈ B, ((∑ s ∈ Q, c s t b : ℕ) : R) * W t b := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Nat.cast_sum, Finset.sum_mul]

theorem p350_prod4 {R ι : Type*} [CommRing R] (B : Finset ι) (f g : ι → ι → R) :
    (∑ a ∈ B, ∑ b ∈ B, f a b) * (∑ c ∈ B, ∑ d ∈ B, g c d)
      = ∑ s ∈ B ×ˢ (B ×ˢ (B ×ˢ B)), f s.1 s.2.1 * g s.2.2.1 s.2.2.2 := by
  rw [Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.mul_sum]

/-- the identity as an identity of polynomial expressions in two alphabets -/
theorem p350_idR {R : Type*} [CommRing R] (k l : OMA.S_mo_87328.Part) (D : ℕ)
    (hk : p350_inBox D k) (hl : p350_inBox D l) (hs : p350_ps D k.1 + p350_ps D l.1 ≤ D)
    (u v : Fin D → R) :
    ∑ t ∈ p350_Box D, ∑ b ∈ p350_Box D,
        ((∑ r ∈ p350_Box D, Nat.card (OMA.S_mo_87328.LR k l r) * Nat.card (OMA.S_mo_87328.LR t b r) : ℕ) : R) *
        (p350_S p350_z t.1 D (D+D) u * p350_S p350_z b.1 D (D+D) v)
      = ∑ t ∈ p350_Box D, ∑ b ∈ p350_Box D,
        ((∑ s ∈ p350_Box D ×ˢ (p350_Box D ×ˢ (p350_Box D ×ˢ p350_Box D)),
            Nat.card (OMA.S_mo_87328.LR s.1 s.2.1 k) * Nat.card (OMA.S_mo_87328.LR s.2.2.1 s.2.2.2 l) *
            Nat.card (OMA.S_mo_87328.LR s.1 s.2.2.1 t) * Nat.card (OMA.S_mo_87328.LR s.2.1 s.2.2.2 b) : ℕ) : R) *
        (p350_S p350_z t.1 D (D+D) u * p350_S p350_z b.1 D (D+D) v) := by
  have hA : p350_S p350_z k.1 (D+D) (D+D) (Fin.append u v) * p350_S p350_z l.1 (D+D) (D+D) (Fin.append u v)
      = ∑ r ∈ p350_Box D, ∑ t ∈ p350_Box D, ∑ b ∈ p350_Box D,
          ((Nat.card (OMA.S_mo_87328.LR k l r) * Nat.card (OMA.S_mo_87328.LR t b r) : ℕ) : R) *
          (p350_S p350_z t.1 D (D+D) u * p350_S p350_z b.1 D (D+D) v) := by
    rw [p350_PRc k l (D+D) D (Nat.le_add_right D D) le_rfl hk hl hs (Fin.append u v)]
    exact Finset.sum_congr rfl (fun r _ => p350_termA k l r D hk hl hs u v)
  have hB : p350_S p350_z k.1 (D+D) (D+D) (Fin.append u v) * p350_S p350_z l.1 (D+D) (D+D) (Fin.append u v)
      = ∑ s ∈ p350_Box D ×ˢ (p350_Box D ×ˢ (p350_Box D ×ˢ p350_Box D)),
          ∑ t ∈ p350_Box D, ∑ b ∈ p350_Box D,
          ((Nat.card (OMA.S_mo_87328.LR s.1 s.2.1 k) * Nat.card (OMA.S_mo_87328.LR s.2.2.1 s.2.2.2 l) *
            Nat.card (OMA.S_mo_87328.LR s.1 s.2.2.1 t) * Nat.card (OMA.S_mo_87328.LR s.2.1 s.2.2.2 b) : ℕ) : R) *
          (p350_S p350_z t.1 D (D+D) u * p350_S p350_z b.1 D (D+D) v) := by
    rw [p350_expand k D hk (by omega) u v, p350_expand l D hl (by omega) u v, p350_prod4]
    exact Finset.sum_congr rfl
      (fun s _ => p350_termB k l D hk hl hs u v s.1 s.2.1 s.2.2.1 s.2.2.2)
  rw [← p350_algB (p350_Box D) (p350_Box D)
      (fun r t b => Nat.card (OMA.S_mo_87328.LR k l r) * Nat.card (OMA.S_mo_87328.LR t b r))
      (fun t b => p350_S p350_z t.1 D (D+D) u * p350_S p350_z b.1 D (D+D) v),
    ← p350_algB (p350_Box D ×ˢ (p350_Box D ×ˢ (p350_Box D ×ˢ p350_Box D))) (p350_Box D)
      (fun s t b => Nat.card (OMA.S_mo_87328.LR s.1 s.2.1 k) * Nat.card (OMA.S_mo_87328.LR s.2.2.1 s.2.2.2 l) *
            Nat.card (OMA.S_mo_87328.LR s.1 s.2.2.1 t) * Nat.card (OMA.S_mo_87328.LR s.2.1 s.2.2.2 b))
      (fun t b => p350_S p350_z t.1 D (D+D) u * p350_S p350_z b.1 D (D+D) v)]
  exact hA.symm.trans hB

/-- coefficient extraction in two alphabets -/
theorem p350_extract (D : ℕ) (f g : OMA.S_mo_87328.Part → OMA.S_mo_87328.Part → ℕ)
    (h : ∑ t ∈ p350_Box D, ∑ b ∈ p350_Box D,
          ((f t b : ℕ) : MvPolynomial (Fin D) (MvPolynomial (Fin D) ℤ)) *
          (p350_S p350_z t.1 D (D+D)
              (fun i => MvPolynomial.C (MvPolynomial.X i) : Fin D → MvPolynomial (Fin D) (MvPolynomial (Fin D) ℤ)) *
            p350_S p350_z b.1 D (D+D)
              (MvPolynomial.X : Fin D → MvPolynomial (Fin D) (MvPolynomial (Fin D) ℤ)))
       = ∑ t ∈ p350_Box D, ∑ b ∈ p350_Box D,
          ((g t b : ℕ) : MvPolynomial (Fin D) (MvPolynomial (Fin D) ℤ)) *
          (p350_S p350_z t.1 D (D+D)
              (fun i => MvPolynomial.C (MvPolynomial.X i) : Fin D → MvPolynomial (Fin D) (MvPolynomial (Fin D) ℤ)) *
            p350_S p350_z b.1 D (D+D)
              (MvPolynomial.X : Fin D → MvPolynomial (Fin D) (MvPolynomial (Fin D) ℤ)))) :
    ∀ t ∈ p350_Box D, ∀ b ∈ p350_Box D, f t b = g t b := by
  have key : ∀ f : OMA.S_mo_87328.Part → OMA.S_mo_87328.Part → ℕ,
      ∑ t ∈ p350_Box D, ∑ b ∈ p350_Box D,
          ((f t b : ℕ) : MvPolynomial (Fin D) (MvPolynomial (Fin D) ℤ)) *
          (p350_S p350_z t.1 D (D+D)
              (fun i => MvPolynomial.C (MvPolynomial.X i) : Fin D → MvPolynomial (Fin D) (MvPolynomial (Fin D) ℤ)) *
            p350_S p350_z b.1 D (D+D)
              (MvPolynomial.X : Fin D → MvPolynomial (Fin D) (MvPolynomial (Fin D) ℤ)))
        = ∑ b ∈ p350_Box D, MvPolynomial.C (∑ t ∈ p350_Box D, MvPolynomial.C ((f t b : ℕ) : ℤ) *
            p350_S p350_z t.1 D (D+D) (MvPolynomial.X : Fin D → MvPolynomial (Fin D) ℤ)) *
          p350_S p350_z b.1 D (D+D)
            (MvPolynomial.X : Fin D → MvPolynomial (Fin D) (MvPolynomial (Fin D) ℤ)) := by
    intro f
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [← p350_S_map (MvPolynomial.C : MvPolynomial (Fin D) ℤ →+* MvPolynomial (Fin D) (MvPolynomial (Fin D) ℤ))
      p350_z t.1 D (D+D) MvPolynomial.X, map_mul]
    have e : (MvPolynomial.C (MvPolynomial.C ((f t b : ℕ) : ℤ)) : MvPolynomial (Fin D) (MvPolynomial (Fin D) ℤ))
        = ((f t b : ℕ) : MvPolynomial (Fin D) (MvPolynomial (Fin D) ℤ)) := by
      rw [map_natCast, map_natCast]
    rw [e, mul_assoc]
  rw [key f, key g] at h
  intro t ht b hb
  have h1 := p350_LI (MvPolynomial (Fin D) ℤ) D (D+D) (Nat.le_add_right D D) (p350_Box D)
    (fun n hn i hi => ((p350_mem_Box D n).mp hn).2 i hi) _ _ h b hb
  have h2 := p350_LI ℤ D (D+D) (Nat.le_add_right D D) (p350_Box D)
    (fun n hn i hi => ((p350_mem_Box D n).mp hn).2 i hi)
    (fun t => ((f t b : ℕ) : ℤ)) (fun t => ((g t b : ℕ) : ℤ)) h1 t ht
  exact Nat.cast_injective h2

/-- the identity of LR numbers, sums over the box -/
theorem p350_id_nat (k l m n : OMA.S_mo_87328.Part) (D : ℕ)
    (hk : p350_inBox D k) (hl : p350_inBox D l) (hs : p350_ps D k.1 + p350_ps D l.1 ≤ D)
    (hm : p350_inBox D m) (hn : p350_inBox D n) :
    ∑ r ∈ p350_Box D, Nat.card (OMA.S_mo_87328.LR k l r) * Nat.card (OMA.S_mo_87328.LR m n r)
      = ∑ s ∈ p350_Box D ×ˢ (p350_Box D ×ˢ (p350_Box D ×ˢ p350_Box D)),
          Nat.card (OMA.S_mo_87328.LR s.1 s.2.1 k) * Nat.card (OMA.S_mo_87328.LR s.2.2.1 s.2.2.2 l) *
          Nat.card (OMA.S_mo_87328.LR s.1 s.2.2.1 m) * Nat.card (OMA.S_mo_87328.LR s.2.1 s.2.2.2 n) :=
  p350_extract D
    (fun t b => ∑ r ∈ p350_Box D,
      Nat.card (OMA.S_mo_87328.LR k l r) * Nat.card (OMA.S_mo_87328.LR t b r))
    (fun t b => ∑ s ∈ p350_Box D ×ˢ (p350_Box D ×ˢ (p350_Box D ×ˢ p350_Box D)),
      Nat.card (OMA.S_mo_87328.LR s.1 s.2.1 k) * Nat.card (OMA.S_mo_87328.LR s.2.2.1 s.2.2.2 l) *
      Nat.card (OMA.S_mo_87328.LR s.1 s.2.2.1 t) * Nat.card (OMA.S_mo_87328.LR s.2.1 s.2.2.2 b))
    (p350_idR k l D hk hl hs
      (fun i => MvPolynomial.C (MvPolynomial.X i) : Fin D → MvPolynomial (Fin D) (MvPolynomial (Fin D) ℤ))
      (MvPolynomial.X : Fin D → MvPolynomial (Fin D) (MvPolynomial (Fin D) ℤ)))
    m ((p350_mem_Box D m).mpr hm) n ((p350_mem_Box D n).mpr hn)

theorem p350_card_sigma {α : Type} (F : α → Type) (T : Finset α) (hfin : ∀ a, Finite (F a))
    (hT : ∀ a, a ∉ T → IsEmpty (F a)) :
    Finite (Σ a, F a) ∧ Nat.card (Σ a, F a) = ∑ a ∈ T, Nat.card (F a) := by
  classical
  let e : (Σ a : T, F a.1) ≃ (Σ a, F a) :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, Classical.byContradiction (fun h => @IsEmpty.false _ (hT x.1 h) x.2)⟩, x.2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  have hfin2 : ∀ a : T, Finite (F a.1) := fun a => hfin a.1
  refine ⟨Finite.of_equiv _ e, ?_⟩
  rw [← Nat.card_congr e, Nat.card_sigma, Finset.sum_coe_sort T (fun a => Nat.card (F a))]

end Mo87328Corrected

open OMA.S_mo_87328 Mo87328Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_87328.main := by
  intro k l m n
  obtain ⟨D, hk, hl, hm, hn, hs⟩ := p350_exD k l m n
  have fL : ∀ r : OMA.S_mo_87328.Part,
      Finite (OMA.S_mo_87328.LR k l r × OMA.S_mo_87328.LR m n r) := fun r => by
    have h1 := p350_LR_finite k l r
    have h2 := p350_LR_finite m n r
    exact inferInstance
  have fR : ∀ s : OMA.S_mo_87328.Part × OMA.S_mo_87328.Part × OMA.S_mo_87328.Part × OMA.S_mo_87328.Part,
      Finite (OMA.S_mo_87328.LR s.1 s.2.1 k × OMA.S_mo_87328.LR s.2.2.1 s.2.2.2 l ×
        OMA.S_mo_87328.LR s.1 s.2.2.1 m × OMA.S_mo_87328.LR s.2.1 s.2.2.2 n) := fun s => by
    have h1 := p350_LR_finite s.1 s.2.1 k
    have h2 := p350_LR_finite s.2.2.1 s.2.2.2 l
    have h3 := p350_LR_finite s.1 s.2.2.1 m
    have h4 := p350_LR_finite s.2.1 s.2.2.2 n
    exact inferInstance
  have cL := p350_card_sigma
    (fun r : OMA.S_mo_87328.Part => OMA.S_mo_87328.LR k l r × OMA.S_mo_87328.LR m n r)
    (p350_Box D) fL
    (fun r hr => ⟨fun x => hr ((p350_mem_Box D r).mpr
      (p350_LR_box_c k l r D hk hl (by omega) x.1).1)⟩)
  have cR := p350_card_sigma
    (fun s : OMA.S_mo_87328.Part × OMA.S_mo_87328.Part × OMA.S_mo_87328.Part × OMA.S_mo_87328.Part =>
      OMA.S_mo_87328.LR s.1 s.2.1 k × OMA.S_mo_87328.LR s.2.2.1 s.2.2.2 l ×
        OMA.S_mo_87328.LR s.1 s.2.2.1 m × OMA.S_mo_87328.LR s.2.1 s.2.2.2 n)
    (p350_Box D ×ˢ (p350_Box D ×ˢ (p350_Box D ×ˢ p350_Box D))) fR
    (fun s hs' => ⟨fun x => hs' (by
      have b1 := p350_LR_box_ab s.1 s.2.1 k D hk (by omega) x.1
      have b2 := p350_LR_box_ab s.2.2.1 s.2.2.2 l D hl (by omega) x.2.1
      simp only [Finset.mem_product, p350_mem_Box]
      exact ⟨b1.1, b1.2.1, b2.1, b2.2.1⟩)⟩)
  have hL := cL.1
  have hR := cR.1
  refine Finite.card_eq.mp ?_
  rw [cL.2, cR.2]
  simp only [Nat.card_prod]
  rw [p350_id_nat k l m n D hk hl (by omega) hm hn]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Nat.mul_assoc, Nat.mul_assoc]
