import OMAStatements.S_oeis_a205494

import Mathlib

/-!
# A205494: column 4 of the zig-zag Eulerian array A205497 has the entry's generating function

Let Om(t, n) be the number of words h of length n + 1 over t letters with h_i ≤ h_(i+1) for even i and
h_i ≥ h_(i+1) for odd i. Sorting bijection: such words correspond to pairs (σ, c), σ an up-down permutation
and c a weakly increasing map that is strict at the big returns of σ (sort the positions by the key
(h_i, λ_i), λ_i = i for even i and i + 2 for odd i). Hence Om(t, n) = Σ_σ C(t + n − bigReturns σ, n + 1), and
inverting, T(n + 1, 4) = Σ_(i<6) (−1)^i C(n + 2, i) Om(5 − i, n). Complementing the letters at odd positions
turns the word condition into g_i + g_(i+1) < t, a transfer-matrix count; the series Σ_n C(n + 7, i) v_t(n + 5, a) X^n
satisfy explicit linear systems, which give the rational generating function. The values T(n + 6, 4) for
n ≤ 20 follow from the same recursion.
-/

namespace OeisA205494Corrected
open OMA.S_oeis_a205494

-- MODULE 0: definitions used by the proof
def p475_v (t : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, a => ∑ b ∈ Finset.range (t - a), p475_v t n b

def p475_Om (t n : ℕ) : ℕ := ∑ a ∈ Finset.range t, p475_v t n a

def p475_lam (i : ℕ) : ℕ := if i % 2 = 0 then i else i + 2

def p475_A (n t : ℕ) (h : Fin (n + 1) → Fin t) : Prop :=
  ∀ i j : Fin (n + 1), j.val = i.val + 1 → (Even i.val → h i ≤ h j) ∧ (Odd i.val → h j ≤ h i)

def p475_Adm {n t : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (c : Fin (n + 1) → Fin t) : Prop :=
  ∀ i : Fin n, c i.castSucc ≤ c i.succ ∧
    ((σ.symm i.succ).val + 1 < (σ.symm i.castSucc).val → c i.castSucc < c i.succ)

def p475_w2 : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 => match p475_w2 n with
    | (a, b) => (a + b, a)

def p475_w3 : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, 1, 1)
  | n + 1 => match p475_w3 n with
    | (a, b, c) => (a + b + c, a + b, a)

def p475_w4 : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (1, 1, 1, 1)
  | n + 1 => match p475_w4 n with
    | (a, b, c, d) => (a + b + c + d, a + b + c, a + b, a)

def p475_w5 : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | 0 => (1, 1, 1, 1, 1)
  | n + 1 => match p475_w5 n with
    | (a, b, c, d, e) => (a + b + c + d + e, a + b + c + d, a + b + c, a + b, a)

def p475_Tc (n : ℕ) : ℤ :=
  (((p475_w5 n).1 + (p475_w5 n).2.1 + (p475_w5 n).2.2.1 + (p475_w5 n).2.2.2.1 + (p475_w5 n).2.2.2.2 : ℕ) : ℤ)
  - (Nat.choose (n + 2) 1 : ℤ) *
    (((p475_w4 n).1 + (p475_w4 n).2.1 + (p475_w4 n).2.2.1 + (p475_w4 n).2.2.2 : ℕ) : ℤ)
  + (Nat.choose (n + 2) 2 : ℤ) * (((p475_w3 n).1 + (p475_w3 n).2.1 + (p475_w3 n).2.2 : ℕ) : ℤ)
  - (Nat.choose (n + 2) 3 : ℤ) * (((p475_w2 n).1 + (p475_w2 n).2 : ℕ) : ℤ)
  + (Nat.choose (n + 2) 4 : ℤ)

-- MODULE 1: transfer lemma for words with a condition on consecutive letters
theorem p475_fiber {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (P : α → Prop) (f : α → β) :
    Nat.card {x : α // P x} = ∑ b : β, Nat.card {x : α // P x ∧ f x = b} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (fun x _ => Finset.mem_univ (f x))]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.filter_filter]

theorem p475_tm_zero (t : ℕ) (R : ℕ → Fin t → Fin t → Prop) (b : Fin t) :
    Nat.card {w : Fin 1 → Fin t // (∀ i : Fin 0, R i.val (w i.castSucc) (w i.succ)) ∧ w (Fin.last 0) = b} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun x y => ?_⟩, ⟨⟨fun _ => b, fun i => i.elim0, rfl⟩⟩⟩
  apply Subtype.ext
  funext i
  have hi : i = Fin.last 0 := Subsingleton.elim _ _
  rw [hi, x.2.2, y.2.2]

theorem p475_tm_succ (t : ℕ) (R : ℕ → Fin t → Fin t → Prop) (n : ℕ) (b : Fin t) :
    Nat.card {w : Fin (n + 2) → Fin t //
        (∀ i : Fin (n + 1), R i.val (w i.castSucc) (w i.succ)) ∧ w (Fin.last (n + 1)) = b} =
      ∑ a : Fin t, Nat.card {w : Fin (n + 1) → Fin t //
        ((∀ i : Fin n, R i.val (w i.castSucc) (w i.succ)) ∧ w (Fin.last n) = a) ∧ R n a b} := by
  rw [← Nat.card_sigma]
  refine Nat.card_congr ⟨fun w => ⟨w.1 (Fin.last n).castSucc, ⟨fun i => w.1 i.castSucc, ⟨fun i => ?_, rfl⟩, ?_⟩⟩,
    fun p => ⟨Fin.snoc p.2.1 b, fun i => ?_, ?_⟩, fun w => ?_, fun p => ?_⟩
  · have h := w.2.1 i.castSucc
    rw [Fin.succ_castSucc] at h
    exact h
  · have h := w.2.1 (Fin.last n)
    rw [Fin.succ_last, w.2.2] at h
    exact h
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · have h := p.2.2.2
      rw [Fin.succ_last]
      rw [Fin.snoc_castSucc, Fin.snoc_last, p.2.2.1.2]
      exact h
    · have h := p.2.2.1.1 j
      rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact h
  · exact Fin.snoc_last _ _
  · apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · show (Fin.snoc (fun i => w.1 i.castSucc) b : Fin (n + 2) → Fin t) (Fin.last (n + 1)) = w.1 (Fin.last (n + 1))
      rw [Fin.snoc_last, w.2.2]
    · show (Fin.snoc (fun i => w.1 i.castSucc) b : Fin (n + 2) → Fin t) j.castSucc = w.1 j.castSucc
      rw [Fin.snoc_castSucc]
  · obtain ⟨a, w, hw⟩ := p
    have ha : (Fin.snoc w b : Fin (n + 2) → Fin t) (Fin.last n).castSucc = a := by
      rw [Fin.snoc_castSucc, hw.1.2]
    have hw2 : (fun i : Fin (n + 1) => (Fin.snoc w b : Fin (n + 2) → Fin t) i.castSucc) = w := by
      funext i
      rw [Fin.snoc_castSucc]
    refine Sigma.ext ha ?_
    subst ha
    apply heq_of_eq
    apply Subtype.ext
    exact hw2

-- MODULE 2: alternating words are counted by the transfer vectors
theorem p475_adj {n : ℕ} (P : Fin (n + 1) → Fin (n + 1) → Prop) :
    (∀ i j : Fin (n + 1), j.val = i.val + 1 → P i j) ↔ ∀ i : Fin n, P i.castSucc i.succ := by
  constructor
  · intro h i
    exact h i.castSucc i.succ rfl
  · intro h i j hij
    have hi : i.val < n := by
      have := j.isLt
      omega
    have e1 : i = (⟨i.val, hi⟩ : Fin n).castSucc := Fin.ext rfl
    have e2 : j = (⟨i.val, hi⟩ : Fin n).succ := Fin.ext hij
    have h3 := h ⟨i.val, hi⟩
    rw [← e1, ← e2] at h3
    exact h3

theorem p475_cardG_last (t n : ℕ) : ∀ b : Fin t,
    Nat.card {w : Fin (n + 1) → Fin t //
      (∀ i : Fin n, (w i.castSucc).val + (w i.succ).val < t) ∧ w (Fin.last n) = b} = p475_v t n b.val := by
  induction n with
  | zero =>
    intro b
    exact p475_tm_zero t (fun _ x y => x.val + y.val < t) b
  | succ n ih =>
    intro b
    rw [p475_tm_succ t (fun _ x y => x.val + y.val < t) n b]
    have h1 : ∀ x : Fin t, Nat.card {w : Fin (n + 1) → Fin t //
        ((∀ i : Fin n, (w i.castSucc).val + (w i.succ).val < t) ∧ w (Fin.last n) = x) ∧ x.val + b.val < t} =
        if x.val + b.val < t then p475_v t n x.val else 0 := by
      intro x
      by_cases hx : x.val + b.val < t
      · rw [if_pos hx, ← ih x]
        exact Nat.card_congr (Equiv.subtypeEquivRight (fun w => ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩))
      · rw [if_neg hx]
        have : IsEmpty {w : Fin (n + 1) → Fin t //
          ((∀ i : Fin n, (w i.castSucc).val + (w i.succ).val < t) ∧ w (Fin.last n) = x) ∧ x.val + b.val < t} :=
          ⟨fun w => hx w.2.2⟩
        exact Nat.card_of_isEmpty
    rw [Finset.sum_congr rfl (fun x _ => h1 x)]
    rw [Fin.sum_univ_eq_sum_range (fun x => if x + b.val < t then p475_v t n x else 0) t]
    rw [← Finset.sum_filter]
    show _ = ∑ x ∈ Finset.range (t - b.val), p475_v t n x
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    omega

theorem p475_cardG (t n : ℕ) :
    Nat.card {w : Fin (n + 1) → Fin t // ∀ i : Fin n, (w i.castSucc).val + (w i.succ).val < t} = p475_Om t n := by
  rw [p475_fiber (fun w : Fin (n + 1) → Fin t => ∀ i : Fin n, (w i.castSucc).val + (w i.succ).val < t)
    (fun w => w (Fin.last n))]
  rw [Finset.sum_congr rfl (fun b _ => p475_cardG_last t n b)]
  rw [Fin.sum_univ_eq_sum_range (fun x => p475_v t n x) t]
  rfl

def p475_flip (n t : ℕ) (h : Fin (n + 1) → Fin t) : Fin (n + 1) → Fin t :=
  fun i => if i.val % 2 = 0 then h i else Fin.rev (h i)

theorem p475_flip_flip (n t : ℕ) (h : Fin (n + 1) → Fin t) : p475_flip n t (p475_flip n t h) = h := by
  funext i
  unfold p475_flip
  by_cases hi : i.val % 2 = 0
  · rw [if_pos hi, if_pos hi]
  · rw [if_neg hi, if_neg hi, Fin.rev_rev]

theorem p475_flip_iff (n t : ℕ) (h : Fin (n + 1) → Fin t) :
    p475_A n t h ↔ ∀ i : Fin n, (p475_flip n t h i.castSucc).val + (p475_flip n t h i.succ).val < t := by
  unfold p475_A
  rw [p475_adj (fun i j => (Even i.val → h i ≤ h j) ∧ (Odd i.val → h j ≤ h i))]
  refine forall_congr' (fun i => ?_)
  have ha := (h i.castSucc).isLt
  have hb := (h i.succ).isLt
  unfold p475_flip
  rw [Fin.val_castSucc, Fin.val_succ, Fin.le_def, Fin.le_def, Nat.even_iff, Nat.odd_iff]
  by_cases hi : i.val % 2 = 0
  · have hi2 : ¬ ((i.val + 1) % 2 = 0) := by omega
    rw [if_pos hi, if_neg hi2, Fin.val_rev]
    constructor
    · intro hh
      have := hh.1 hi
      omega
    · intro hh
      refine ⟨fun _ => by omega, fun h1 => by omega⟩
  · have hi2 : (i.val + 1) % 2 = 0 := by omega
    rw [if_neg hi, if_pos hi2, Fin.val_rev]
    constructor
    · intro hh
      have := hh.2 (by omega)
      omega
    · intro hh
      refine ⟨fun h1 => by omega, fun _ => by omega⟩

theorem p475_cardA (n t : ℕ) : Nat.card {h : Fin (n + 1) → Fin t // p475_A n t h} = p475_Om t n := by
  rw [← p475_cardG t n]
  exact Nat.card_congr (Equiv.subtypeEquiv (Function.Involutive.toPerm (p475_flip n t) (p475_flip_flip n t))
    (fun h => p475_flip_iff n t h))

-- MODULE 3: number of weakly increasing maps that are strict at the big returns
theorem p475_hockey (e n : ℕ) (he : e ≤ n) (B : ℕ) :
    ∑ x ∈ Finset.range B, Nat.choose (x + e) n = Nat.choose (B + e) (n + 1) := by
  induction B with
  | zero =>
    rw [Finset.sum_range_zero, Nat.zero_add]
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  | succ B ih =>
    rw [Finset.sum_range_succ, ih, show B + 1 + e = (B + e) + 1 by omega, Nat.choose_succ_succ, Nat.add_comm]

theorem p475_eps_le (ε : ℕ → ℕ) (hε : ∀ i, ε i ≤ 1) (n : ℕ) : ∑ i ∈ Finset.range n, ε i ≤ n := by
  induction n with
  | zero => rw [Finset.sum_range_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := hε n
    omega

theorem p475_cardM_last (t : ℕ) (ε : ℕ → ℕ) (hε : ∀ i, ε i ≤ 1) (n : ℕ) : ∀ b : Fin t,
    Nat.card {w : Fin (n + 1) → Fin t //
      (∀ i : Fin n, (w i.castSucc).val + ε i.val ≤ (w i.succ).val) ∧ w (Fin.last n) = b} =
      Nat.choose (b.val + (n - ∑ i ∈ Finset.range n, ε i)) n := by
  induction n with
  | zero =>
    intro b
    rw [Nat.choose_zero_right]
    exact p475_tm_zero t (fun i x y => x.val + ε i ≤ y.val) b
  | succ n ih =>
    intro b
    rw [p475_tm_succ t (fun i x y => x.val + ε i ≤ y.val) n b]
    have h1 : ∀ x : Fin t, Nat.card {w : Fin (n + 1) → Fin t //
        ((∀ i : Fin n, (w i.castSucc).val + ε i.val ≤ (w i.succ).val) ∧ w (Fin.last n) = x) ∧
          x.val + ε n ≤ b.val} =
        if x.val + ε n ≤ b.val then Nat.choose (x.val + (n - ∑ i ∈ Finset.range n, ε i)) n else 0 := by
      intro x
      by_cases hx : x.val + ε n ≤ b.val
      · rw [if_pos hx, ← ih x]
        exact Nat.card_congr (Equiv.subtypeEquivRight (fun w => ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩))
      · rw [if_neg hx]
        have : IsEmpty {w : Fin (n + 1) → Fin t //
          ((∀ i : Fin n, (w i.castSucc).val + ε i.val ≤ (w i.succ).val) ∧ w (Fin.last n) = x) ∧
            x.val + ε n ≤ b.val} := ⟨fun w => hx w.2.2⟩
        exact Nat.card_of_isEmpty
    rw [Finset.sum_congr rfl (fun x _ => h1 x)]
    rw [Fin.sum_univ_eq_sum_range
      (fun x => if x + ε n ≤ b.val then Nat.choose (x + (n - ∑ i ∈ Finset.range n, ε i)) n else 0) t]
    rw [← Finset.sum_filter]
    have hb := b.isLt
    have h2 : (Finset.range t).filter (fun x => x + ε n ≤ b.val) = Finset.range (b.val + 1 - ε n) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have h3 := p475_eps_le ε hε n
    have h4 := hε n
    rw [h2, p475_hockey _ n (Nat.sub_le _ _), Finset.sum_range_succ]
    congr 1
    omega

theorem p475_cardM (t : ℕ) (ε : ℕ → ℕ) (hε : ∀ i, ε i ≤ 1) (n : ℕ) :
    Nat.card {w : Fin (n + 1) → Fin t // ∀ i : Fin n, (w i.castSucc).val + ε i.val ≤ (w i.succ).val} =
      Nat.choose (t + (n - ∑ i ∈ Finset.range n, ε i)) (n + 1) := by
  rw [p475_fiber (fun w : Fin (n + 1) → Fin t => ∀ i : Fin n, (w i.castSucc).val + ε i.val ≤ (w i.succ).val)
    (fun w => w (Fin.last n))]
  rw [Finset.sum_congr rfl (fun b _ => p475_cardM_last t ε hε n b)]
  rw [Fin.sum_univ_eq_sum_range (fun x => Nat.choose (x + (n - ∑ i ∈ Finset.range n, ε i)) n) t]
  exact p475_hockey _ n (Nat.sub_le _ _) t

theorem p475_br_eq {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    bigReturns σ = ∑ i : Fin n, if (σ.symm i.succ).val + 1 < (σ.symm i.castSucc).val then 1 else 0 := by
  rw [← Finset.card_filter]
  unfold bigReturns
  symm
  apply Finset.card_bij (fun i _ => (i.castSucc, i.succ))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨rfl, hi⟩
  · intro x _ y _ h
    have h1 := congrArg (fun p : Fin (n + 1) × Fin (n + 1) => p.1.val) h
    exact Fin.ext h1
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hi : p.1.val < n := by
      have := p.2.isLt
      omega
    have e1 : (⟨p.1.val, hi⟩ : Fin n).castSucc = p.1 := Fin.ext rfl
    have e2 : (⟨p.1.val, hi⟩ : Fin n).succ = p.2 := Fin.ext hp.1.symm
    refine ⟨⟨p.1.val, hi⟩, ?_, Prod.ext e1 e2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [e1, e2]
    exact hp.2

theorem p475_br_le {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : bigReturns σ ≤ n := by
  rw [p475_br_eq σ, ← Finset.card_filter]
  have h := Finset.card_filter_le (Finset.univ : Finset (Fin n))
    (fun i : Fin n => (σ.symm i.succ).val + 1 < (σ.symm i.castSucc).val)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

def p475_eps {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (i : ℕ) : ℕ :=
  if h : i < n then
    (if (σ.symm (⟨i, h⟩ : Fin n).succ).val + 1 < (σ.symm (⟨i, h⟩ : Fin n).castSucc).val then 1 else 0)
  else 0

theorem p475_eps_fin {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    p475_eps σ i.val = if (σ.symm i.succ).val + 1 < (σ.symm i.castSucc).val then 1 else 0 := by
  unfold p475_eps
  rw [dif_pos i.isLt]

theorem p475_cardAdm (n t : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    Nat.card {c : Fin (n + 1) → Fin t // p475_Adm σ c} = Nat.choose (t + n - bigReturns σ) (n + 1) := by
  have hε : ∀ i, p475_eps σ i ≤ 1 := by
    intro i
    unfold p475_eps
    split_ifs <;> omega
  have hsum : ∑ i ∈ Finset.range n, p475_eps σ i = bigReturns σ := by
    rw [p475_br_eq σ, ← Fin.sum_univ_eq_sum_range (fun i => p475_eps σ i) n]
    exact Finset.sum_congr rfl (fun i _ => p475_eps_fin σ i)
  have hle := p475_br_le σ
  have h := p475_cardM t (p475_eps σ) hε n
  rw [hsum, show t + (n - bigReturns σ) = t + n - bigReturns σ by omega] at h
  rw [← h]
  refine Nat.card_congr (Equiv.subtypeEquivRight (fun c => ?_))
  unfold p475_Adm
  refine forall_congr' (fun i => ?_)
  rw [p475_eps_fin σ i, Fin.le_def, Fin.lt_def]
  by_cases hb : (σ.symm i.succ).val + 1 < (σ.symm i.castSucc).val
  · rw [if_pos hb]
    constructor
    · intro hh
      have := hh.2 hb
      omega
    · intro hh
      exact ⟨by omega, fun _ => by omega⟩
  · rw [if_neg hb]
    constructor
    · intro hh
      have := hh.1
      omega
    · intro hh
      exact ⟨by omega, fun h5 => absurd h5 hb⟩

-- MODULE 4: the sorting bijection between alternating words and pairs (up-down permutation, admissible map)
def p475_key {n t : ℕ} (h : Fin (n + 1) → Fin t) (i : Fin (n + 1)) : Lex (ℕ × ℕ) :=
  toLex ((h i).val, p475_lam i.val)

theorem p475_key_lt {n t : ℕ} (h : Fin (n + 1) → Fin t) (i j : Fin (n + 1)) :
    p475_key h i < p475_key h j ↔
      (h i).val ≤ (h j).val ∧ ((h i).val = (h j).val → p475_lam i.val < p475_lam j.val) :=
  Prod.Lex.toLex_lt_toLex'

theorem p475_key_le {n t : ℕ} (h : Fin (n + 1) → Fin t) (i j : Fin (n + 1)) :
    p475_key h i ≤ p475_key h j ↔
      (h i).val ≤ (h j).val ∧ ((h i).val = (h j).val → p475_lam i.val ≤ p475_lam j.val) :=
  Prod.Lex.toLex_le_toLex'

theorem p475_lam_inj (i j : ℕ) (h : p475_lam i = p475_lam j) : i = j := by
  unfold p475_lam at h
  split_ifs at h <;> omega

theorem p475_key_inj {n t : ℕ} (h : Fin (n + 1) → Fin t) : Function.Injective (p475_key h) := by
  intro i j hij
  have h2 : p475_lam i.val = p475_lam j.val := congrArg (fun x : Lex (ℕ × ℕ) => (ofLex x).2) hij
  exact Fin.ext (p475_lam_inj _ _ h2)

theorem p475_comp_mem {n t : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (c : Fin (n + 1) → Fin t)
    (hσ : IsUpDown σ) (hc : p475_Adm σ c) : p475_A n t (c ∘ σ) := by
  have hm : Monotone c := Fin.monotone_iff_le_succ.mpr (fun i => (hc i).1)
  intro i j hij
  exact ⟨fun he => hm (le_of_lt ((hσ i j hij).1 he)), fun ho => hm (le_of_lt ((hσ i j hij).2 ho))⟩

theorem p475_key_strict {n t : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (c : Fin (n + 1) → Fin t)
    (hσ : IsUpDown σ) (hc : p475_Adm σ c) : StrictMono (p475_key (c ∘ σ) ∘ σ.symm) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro a
  rw [Function.comp_apply, Function.comp_apply, p475_key_lt]
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  refine ⟨(hc a).1, fun heq => ?_⟩
  have hnb : ¬ ((σ.symm a.succ).val + 1 < (σ.symm a.castSucc).val) := by
    intro hb
    have h0 := (hc a).2 hb
    rw [Fin.lt_def] at h0
    omega
  have hne : (σ.symm a.castSucc).val ≠ (σ.symm a.succ).val := by
    intro he
    have h0 := congrArg Fin.val (σ.symm.injective (Fin.ext he))
    rw [Fin.val_castSucc, Fin.val_succ] at h0
    omega
  have h1 := hσ (σ.symm a.succ) (σ.symm a.castSucc)
  have h2 := hσ (σ.symm a.castSucc) (σ.symm a.succ)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1 h2
  have hlt : ¬ (a.succ < a.castSucc) := by
    rw [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
    omega
  have F1 : (σ.symm a.castSucc).val = (σ.symm a.succ).val + 1 → (σ.symm a.succ).val % 2 = 1 := by
    intro hp
    by_contra hpar
    exact hlt ((h1 hp).1 (Nat.even_iff.mpr (by omega)))
  have F2 : (σ.symm a.succ).val = (σ.symm a.castSucc).val + 1 → (σ.symm a.castSucc).val % 2 = 0 := by
    intro hp
    by_contra hpar
    exact hlt ((h2 hp).2 (Nat.odd_iff.mpr (by omega)))
  unfold p475_lam
  split_ifs <;> omega

theorem p475_symm_eq_sort {n t : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (c : Fin (n + 1) → Fin t)
    (hσ : IsUpDown σ) (hc : p475_Adm σ c) : σ.symm = Tuple.sort (p475_key (c ∘ σ)) := by
  rw [Tuple.eq_sort_iff]
  have hs := p475_key_strict σ c hσ hc
  exact ⟨hs.monotone, fun i j hij heq => absurd heq (ne_of_lt (hs hij))⟩

theorem p475_sort_lt {n t : ℕ} (h : Fin (n + 1) → Fin t) (p q : Fin (n + 1)) :
    (Tuple.sort (p475_key h)).symm p < (Tuple.sort (p475_key h)).symm q ↔ p475_key h p < p475_key h q := by
  have hm : StrictMono (p475_key h ∘ Tuple.sort (p475_key h)) :=
    (Tuple.monotone_sort _).strictMono_of_injective ((p475_key_inj h).comp (Tuple.sort _).injective)
  have h1 := hm.lt_iff_lt (a := (Tuple.sort (p475_key h)).symm p) (b := (Tuple.sort (p475_key h)).symm q)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
  exact h1.symm

theorem p475_sort_ud {n t : ℕ} (h : Fin (n + 1) → Fin t) (hA : p475_A n t h) :
    IsUpDown (Tuple.sort (p475_key h)).symm := by
  intro i j hij
  have hA' := hA i j hij
  constructor
  · intro he
    rw [p475_sort_lt, p475_key_lt]
    refine ⟨hA'.1 he, fun _ => ?_⟩
    have h0 := Nat.even_iff.mp he
    unfold p475_lam
    rw [hij]
    split_ifs <;> omega
  · intro ho
    rw [p475_sort_lt, p475_key_lt]
    refine ⟨hA'.2 ho, fun _ => ?_⟩
    have h0 := Nat.odd_iff.mp ho
    unfold p475_lam
    rw [hij]
    split_ifs <;> omega

theorem p475_sort_adm {n t : ℕ} (h : Fin (n + 1) → Fin t) :
    p475_Adm (Tuple.sort (p475_key h)).symm (h ∘ Tuple.sort (p475_key h)) := by
  unfold p475_Adm
  intro a
  have hca : a.castSucc ≤ a.succ := by
    rw [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
    omega
  have hle : p475_key h (Tuple.sort (p475_key h) a.castSucc) ≤ p475_key h (Tuple.sort (p475_key h) a.succ) :=
    Tuple.monotone_sort (p475_key h) hca
  rw [p475_key_le] at hle
  refine ⟨hle.1, fun hb => ?_⟩
  rw [Equiv.symm_symm] at hb
  rw [Function.comp_apply, Function.comp_apply, Fin.lt_def]
  by_contra hnot
  have heq : (h (Tuple.sort (p475_key h) a.castSucc)).val = (h (Tuple.sort (p475_key h) a.succ)).val := by
    have := hle.1
    omega
  have h0 := hle.2 heq
  unfold p475_lam at h0
  split_ifs at h0 <;> omega

theorem p475_sort (n t : ℕ) :
    Nat.card {h : Fin (n + 1) → Fin t // p475_A n t h} =
      Nat.card {p : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Fin t) // IsUpDown p.1 ∧ p475_Adm p.1 p.2} := by
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun p : {p : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Fin t) // IsUpDown p.1 ∧ p475_Adm p.1 p.2} =>
      (⟨p.1.2 ∘ p.1.1, p475_comp_mem p.1.1 p.1.2 p.2.1 p.2.2⟩ : {h : Fin (n + 1) → Fin t // p475_A n t h}))
    ⟨?_, ?_⟩)
  · intro p q hpq
    have hh : p.1.2 ∘ p.1.1 = q.1.2 ∘ q.1.1 := congrArg Subtype.val hpq
    have h1 := p475_symm_eq_sort p.1.1 p.1.2 p.2.1 p.2.2
    have h2 := p475_symm_eq_sort q.1.1 q.1.2 q.2.1 q.2.2
    rw [hh] at h1
    have h3 : p.1.1 = q.1.1 := by
      have h4 := congrArg Equiv.symm (h1.trans h2.symm)
      rw [Equiv.symm_symm, Equiv.symm_symm] at h4
      exact h4
    have h5 : p.1.2 = q.1.2 := by
      funext x
      have h6 := congrFun hh (p.1.1.symm x)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h6
      rw [h6, h3, Equiv.apply_symm_apply]
    exact Subtype.ext (Prod.ext h3 h5)
  · intro h
    refine ⟨⟨((Tuple.sort (p475_key h.1)).symm, h.1 ∘ Tuple.sort (p475_key h.1)),
      p475_sort_ud h.1 h.2, p475_sort_adm h.1⟩, ?_⟩
    apply Subtype.ext
    funext x
    show (h.1 ∘ Tuple.sort (p475_key h.1)) ((Tuple.sort (p475_key h.1)).symm x) = h.1 x
    rw [Function.comp_apply, Equiv.apply_symm_apply]

-- MODULE 5: inversion - T(n+1,4) as an alternating sum of the transfer counts
theorem p475_T_card (n k : ℕ) :
    T n k = Nat.card {σ : Equiv.Perm (Fin n) // IsUpDown σ ∧ bigReturns σ = k} := by
  unfold T
  exact (Nat.subtype_card _ (fun σ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])).symm

theorem p475_Om_sum (n t : ℕ) : p475_Om t n = ∑ σ : Equiv.Perm (Fin (n + 1)),
    Nat.card {c : Fin (n + 1) → Fin t // IsUpDown σ ∧ p475_Adm σ c} := by
  rw [← p475_cardA, p475_sort, p475_fiber
    (fun p : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Fin t) => IsUpDown p.1 ∧ p475_Adm p.1 p.2) (fun p => p.1)]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  refine Nat.card_congr ⟨fun x => ⟨x.1.2, ?_⟩, fun c => ⟨(σ, c.1), ⟨c.2, rfl⟩⟩, ?_, ?_⟩
  · obtain ⟨⟨s, c⟩, ⟨h1, h2⟩⟩ := x
    subst h2
    exact h1
  · rintro ⟨⟨s, c⟩, ⟨h1, h2⟩⟩
    subst h2
    rfl
  · intro c
    rfl

theorem p475_card_sig_pos (n t : ℕ) (σ : Equiv.Perm (Fin (n + 1))) (hσ : IsUpDown σ) :
    Nat.card {c : Fin (n + 1) → Fin t // IsUpDown σ ∧ p475_Adm σ c} =
      Nat.choose (t + n - bigReturns σ) (n + 1) := by
  rw [← p475_cardAdm n t σ]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun c => and_iff_right hσ))

theorem p475_card_sig_neg (n t : ℕ) (σ : Equiv.Perm (Fin (n + 1))) (hσ : ¬ IsUpDown σ) :
    Nat.card {c : Fin (n + 1) → Fin t // IsUpDown σ ∧ p475_Adm σ c} = 0 := by
  have : IsEmpty {c : Fin (n + 1) → Fin t // IsUpDown σ ∧ p475_Adm σ c} := ⟨fun c => hσ c.2.1⟩
  exact Nat.card_of_isEmpty

theorem p475_coeff_one_sub_pow (N : ℕ) : ∀ i : ℕ,
    PowerSeries.coeff i ((1 - PowerSeries.X : PowerSeries ℤ) ^ N) = (-1) ^ i * (Nat.choose N i : ℤ) := by
  induction N with
  | zero =>
    intro i
    rw [pow_zero, PowerSeries.coeff_one]
    cases i with
    | zero => rw [if_pos rfl, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
    | succ i => rw [if_neg (Nat.succ_ne_zero i), Nat.choose_zero_succ, Nat.cast_zero, mul_zero]
  | succ N ih =>
    intro i
    rw [pow_succ, mul_sub, mul_one, map_sub]
    cases i with
    | zero => rw [PowerSeries.coeff_zero_mul_X, ih 0, sub_zero, Nat.choose_zero_right, Nat.choose_zero_right]
    | succ i =>
      rw [PowerSeries.coeff_succ_mul_X, ih, ih, Nat.choose_succ_succ]
      push_cast
      ring

theorem p475_W (n d : ℕ) (hd : d ≤ n) :
    ∑ i ∈ Finset.range 6, (-1 : ℤ) ^ i * (Nat.choose (n + 2) i : ℤ) *
      (Nat.choose (5 - i + n - d) (n + 1) : ℤ) = if d = 4 then 1 else 0 := by
  have hP : (PowerSeries.mk fun t => (Nat.choose (t + n - d) (n + 1) : ℤ)) =
      PowerSeries.X ^ (d + 1) * (PowerSeries.mk 1 : PowerSeries ℤ) ^ (n + 2) := by
    rw [show (PowerSeries.mk 1 : PowerSeries ℤ) ^ (n + 2) =
      PowerSeries.mk fun k => ((Nat.choose (n + 1 + k) (n + 1) : ℕ) : ℤ) from
      PowerSeries.mk_one_pow_eq_mk_choose_add ℤ (n + 1)]
    ext t
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
    by_cases h : d + 1 ≤ t
    · rw [if_pos h, PowerSeries.coeff_mk, show t + n - d = n + 1 + (t - (d + 1)) by omega]
    · rw [if_neg h, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have h1 : (1 - PowerSeries.X : PowerSeries ℤ) ^ (n + 2) *
      (PowerSeries.mk fun t => (Nat.choose (t + n - d) (n + 1) : ℤ)) = PowerSeries.X ^ (d + 1) := by
    rw [hP, mul_left_comm, ← mul_pow, mul_comm (1 - PowerSeries.X : PowerSeries ℤ) (PowerSeries.mk 1),
      PowerSeries.mk_one_mul_one_sub_eq_one, one_pow, mul_one]
  have h2 := congrArg (PowerSeries.coeff 5) h1
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i ((1 - PowerSeries.X : PowerSeries ℤ) ^ (n + 2)) *
      PowerSeries.coeff j (PowerSeries.mk fun t => (Nat.choose (t + n - d) (n + 1) : ℤ))) 5] at h2
  simp only [p475_coeff_one_sub_pow, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow] at h2
  rw [show Finset.range 6 = Finset.range (Nat.succ 5) from rfl, h2]
  by_cases h : d = 4
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

theorem p475_formula (n : ℕ) : (T (n + 1) 4 : ℤ) =
    ∑ i ∈ Finset.range 6, (-1 : ℤ) ^ i * (Nat.choose (n + 2) i : ℤ) * (p475_Om (5 - i) n : ℤ) := by
  classical
  have h1 : ∀ i : ℕ, (p475_Om (5 - i) n : ℤ) = ∑ σ : Equiv.Perm (Fin (n + 1)),
      (Nat.card {c : Fin (n + 1) → Fin (5 - i) // IsUpDown σ ∧ p475_Adm σ c} : ℤ) := by
    intro i
    rw [p475_Om_sum n (5 - i), Nat.cast_sum]
  have h2 : ∀ σ : Equiv.Perm (Fin (n + 1)),
      ∑ i ∈ Finset.range 6, (-1 : ℤ) ^ i * (Nat.choose (n + 2) i : ℤ) *
        (Nat.card {c : Fin (n + 1) → Fin (5 - i) // IsUpDown σ ∧ p475_Adm σ c} : ℤ) =
      if IsUpDown σ ∧ bigReturns σ = 4 then 1 else 0 := by
    intro σ
    by_cases hσ : IsUpDown σ
    · rw [Finset.sum_congr rfl (fun i _ => by rw [p475_card_sig_pos n (5 - i) σ hσ]),
        p475_W n _ (p475_br_le σ)]
      by_cases h4 : bigReturns σ = 4
      · rw [if_pos h4, if_pos ⟨hσ, h4⟩]
      · rw [if_neg h4, if_neg (fun h => h4 h.2)]
    · rw [if_neg (fun h => hσ h.1)]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [p475_card_sig_neg n (5 - i) σ hσ, Nat.cast_zero, mul_zero]
  rw [Finset.sum_congr rfl (fun i _ => by rw [h1 i, Finset.mul_sum]), Finset.sum_comm,
    Finset.sum_congr rfl (fun σ _ => h2 σ), Finset.sum_boole, p475_T_card]
  congr 1
  exact Nat.subtype_card _ (fun σ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])

-- MODULE 6: the transfer vectors as tuples; computable form of T(n+1,4)
theorem p475_v_succ (t n a : ℕ) : p475_v t (n + 1) a = ∑ b ∈ Finset.range (t - a), p475_v t n b := rfl

theorem p475_v1 (n : ℕ) : p475_v 1 n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [p475_v_succ, show 1 - 0 = 0 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ih]

theorem p475_w2_eq (n : ℕ) : p475_w2 n = (p475_v 2 n 0, p475_v 2 n 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (match p475_w2 n with | (a, b) => (a + b, a)) = _
    rw [ih]
    simp only [p475_v_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

theorem p475_w3_eq (n : ℕ) : p475_w3 n = (p475_v 3 n 0, p475_v 3 n 1, p475_v 3 n 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (match p475_w3 n with | (a, b, c) => (a + b + c, a + b, a)) = _
    rw [ih]
    simp only [p475_v_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

theorem p475_w4_eq (n : ℕ) : p475_w4 n = (p475_v 4 n 0, p475_v 4 n 1, p475_v 4 n 2, p475_v 4 n 3) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (match p475_w4 n with | (a, b, c, d) => (a + b + c + d, a + b + c, a + b, a)) = _
    rw [ih]
    simp only [p475_v_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

theorem p475_w5_eq (n : ℕ) :
    p475_w5 n = (p475_v 5 n 0, p475_v 5 n 1, p475_v 5 n 2, p475_v 5 n 3, p475_v 5 n 4) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (match p475_w5 n with
      | (a, b, c, d, e) => (a + b + c + d + e, a + b + c + d, a + b + c, a + b, a)) = _
    rw [ih]
    simp only [p475_v_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

theorem p475_Tc_eq (n : ℕ) : (T (n + 1) 4 : ℤ) = p475_Tc n := by
  rw [p475_formula n]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, p475_Om, p475_Tc, p475_w5_eq, p475_w4_eq, p475_w3_eq,
    p475_w2_eq, Nat.cast_add, Nat.cast_one, zero_add, Nat.choose_zero_right]
  rw [p475_v1 n]
  ring

-- MODULE 7: the generating function (generated by tools/p475_gen7.py)
def p475_S (t i a : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (Nat.choose (n + 7) i : ℤ) * (p475_v t (n + 5) a : ℤ)

theorem p475_mk_shift (s : ℕ → ℤ) :
    PowerSeries.mk s = (PowerSeries.C (s 0) : PowerSeries ℤ) + PowerSeries.X * PowerSeries.mk (fun n => s (n + 1)) := by
  ext n
  cases n with
  | zero => rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_C, add_zero]
  | succ n =>
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_C,
      if_neg (Nat.succ_ne_zero n), zero_add]

theorem p475_S_zero (t a k : ℕ) (c : ℤ) (hk : k = t - a) (hc : c = (p475_v t 5 a : ℤ)) :
    p475_S t 0 a = (c : PowerSeries ℤ) + PowerSeries.X * ∑ b ∈ Finset.range k, p475_S t 0 b := by
  unfold p475_S
  rw [p475_mk_shift, hk, hc]
  congr 1
  · rw [Nat.choose_zero_right, Nat.cast_one, one_mul]
    rfl
  · congr 1
    ext n
    rw [PowerSeries.coeff_mk, map_sum]
    simp only [PowerSeries.coeff_mk, Nat.choose_zero_right, Nat.cast_one, one_mul]
    rw [show n + 1 + 5 = (n + 5) + 1 from rfl, p475_v_succ, Nat.cast_sum]

theorem p475_S_succ (t i j a k : ℕ) (c : ℤ) (hj : j = i + 1) (hk : k = t - a)
    (hc : c = (Nat.choose 7 j : ℤ) * (p475_v t 5 a : ℤ)) :
    p475_S t j a = (c : PowerSeries ℤ) +
      PowerSeries.X * ∑ b ∈ Finset.range k, (p475_S t j b + p475_S t i b) := by
  unfold p475_S
  rw [p475_mk_shift, hk, hc, hj]
  congr 2
  ext n
  rw [PowerSeries.coeff_mk, map_sum]
  simp only [PowerSeries.coeff_mk, map_add]
  rw [show n + 1 + 7 = (n + 7) + 1 from rfl, Nat.choose_succ_succ, show n + 1 + 5 = (n + 5) + 1 from rfl,
    p475_v_succ, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  push_cast
  ring

theorem p475_v1_5_0 : p475_v 1 5 0 = 1 := p475_v1 5

theorem p475_alg1 {R : Type} [CommRing R] (x s00 s10 s20 s30 s40 : R)
    (h00 : s00 = 1 + x * (s00))
    (h10 : s10 = 7 + x * (s10 + s00))
    (h20 : s20 = 21 + x * (s20 + s10))
    (h30 : s30 = 35 + x * (s30 + s20))
    (h40 : s40 = 35 + x * (s40 + s30))
    : (s40) * (1 - x) ^ 5 =
      35 - 105 * x + 126 * x ^ 2 - 70 * x ^ 3 + 15 * x ^ 4 := by
  linear_combination (x ^ 4) * h00 + (x ^ 3 - x ^ 4) * h10 + (x ^ 2 - 2 * x ^ 3 + x ^ 4) * h20 + (x - 3 * x ^ 2 + 3 * x ^ 3 - x ^ 4) * h30
    + (1 - 4 * x + 6 * x ^ 2 - 4 * x ^ 3 + x ^ 4) * h40

theorem p475_block1 : (p475_S 1 4 0) *
      (1 - PowerSeries.X) ^ 5 =
      35 - 105 * PowerSeries.X + 126 * PowerSeries.X ^ 2 - 70 * PowerSeries.X ^ 3 + 15 * PowerSeries.X ^ 4 := by
  refine p475_alg1 PowerSeries.X (p475_S 1 0 0) (p475_S 1 1 0)
    (p475_S 1 2 0) (p475_S 1 3 0) (p475_S 1 4 0)
    ?_ ?_ ?_ ?_ ?_
  · have h0 := p475_S_zero 1 0 1 1 rfl (by rw [p475_v1_5_0]; rfl)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_one] using h0
  · have h0 := p475_S_succ 1 0 1 0 1 7 rfl rfl (by rw [p475_v1_5_0]; decide)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_succ 1 1 2 0 1 21 rfl rfl (by rw [p475_v1_5_0]; decide)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_succ 1 2 3 0 1 35 rfl rfl (by rw [p475_v1_5_0]; decide)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_succ 1 3 4 0 1 35 rfl rfl (by rw [p475_v1_5_0]; decide)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0

theorem p475_w2_5 : p475_w2 5 = (13, 8) := by decide

theorem p475_v2_5_0 : p475_v 2 5 0 = 13 := by
  have h := p475_w2_eq 5
  rw [p475_w2_5] at h
  exact (congrArg (fun p : ℕ × ℕ => p.1) h).symm

theorem p475_v2_5_1 : p475_v 2 5 1 = 8 := by
  have h := p475_w2_eq 5
  rw [p475_w2_5] at h
  exact (congrArg (fun p : ℕ × ℕ => p.2) h).symm

theorem p475_alg2 {R : Type} [CommRing R] (x s00 s01 s10 s11 s20 s21 s30 s31 : R)
    (h00 : s00 = 13 + x * (s00 + s01))
    (h01 : s01 = 8 + x * (s00))
    (h10 : s10 = 91 + x * (s10 + s00 + (s11 + s01)))
    (h11 : s11 = 56 + x * (s10 + s00))
    (h20 : s20 = 273 + x * (s20 + s10 + (s21 + s11)))
    (h21 : s21 = 168 + x * (s20 + s10))
    (h30 : s30 = 455 + x * (s30 + s20 + (s31 + s21)))
    (h31 : s31 = 280 + x * (s30 + s20))
    : (s30 + s31) * (1 - x - x ^ 2) ^ 4 =
      735 - 1036 * x - 1526 * x ^ 2 + 1888 * x ^ 3 + 1837 * x ^ 4 - 860 * x ^ 5 - 1120 * x ^ 6 - 260 * x ^ 7 := by
  linear_combination (5 * x ^ 3 + 12 * x ^ 4 + 12 * x ^ 5 + 4 * x ^ 6 + x ^ 7) * h00 + (3 * x ^ 3 + 8 * x ^ 4 + 6 * x ^ 5 + 4 * x ^ 6) * h01
    + (3 * x ^ 2 + 3 * x ^ 3 - 6 * x ^ 4 - 8 * x ^ 5 - 4 * x ^ 6 - x ^ 7) * h10 + (2 * x ^ 2 + x ^ 3 - 2 * x ^ 4 - 6 * x ^ 5
    - 3 * x ^ 6) * h11 + (2 * x - 2 * x ^ 2 - 5 * x ^ 3 + 5 * x ^ 5 + 4 * x ^ 6 + x ^ 7) * h20 + (x - 5 * x ^ 3 + 5 * x ^ 5
    + 2 * x ^ 6) * h21 + (1 - 2 * x - 3 * x ^ 2 + 5 * x ^ 3 + 5 * x ^ 4 - 3 * x ^ 5 - 4 * x ^ 6 - x ^ 7) * h30 + (1
    - 3 * x + 5 * x ^ 3 - 3 * x ^ 5 - x ^ 6) * h31

theorem p475_block2 : (p475_S 2 3 0 + p475_S 2 3 1) *
      (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 4 =
      735 - 1036 * PowerSeries.X - 1526 * PowerSeries.X ^ 2 + 1888 * PowerSeries.X ^ 3 + 1837 * PowerSeries.X ^ 4 - 860 * PowerSeries.X ^ 5
        - 1120 * PowerSeries.X ^ 6 - 260 * PowerSeries.X ^ 7 := by
  refine p475_alg2 PowerSeries.X (p475_S 2 0 0) (p475_S 2 0 1) (p475_S 2 1 0) (p475_S 2 1 1)
    (p475_S 2 2 0) (p475_S 2 2 1) (p475_S 2 3 0) (p475_S 2 3 1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have h0 := p475_S_zero 2 0 2 13 rfl (by rw [p475_v2_5_0]; rfl)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_zero 2 1 1 8 rfl (by rw [p475_v2_5_1]; rfl)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_succ 2 0 1 0 2 91 rfl rfl (by rw [p475_v2_5_0]; decide)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_succ 2 0 1 1 1 56 rfl rfl (by rw [p475_v2_5_1]; decide)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_succ 2 1 2 0 2 273 rfl rfl (by rw [p475_v2_5_0]; decide)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_succ 2 1 2 1 1 168 rfl rfl (by rw [p475_v2_5_1]; decide)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_succ 2 2 3 0 2 455 rfl rfl (by rw [p475_v2_5_0]; decide)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_succ 2 2 3 1 1 280 rfl rfl (by rw [p475_v2_5_1]; decide)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0

theorem p475_w3_5 : p475_w3 5 = (70, 56, 31) := by decide

theorem p475_v3_5_0 : p475_v 3 5 0 = 70 := by
  have h := p475_w3_eq 5
  rw [p475_w3_5] at h
  exact (congrArg (fun p : ℕ × ℕ × ℕ => p.1) h).symm

theorem p475_v3_5_1 : p475_v 3 5 1 = 56 := by
  have h := p475_w3_eq 5
  rw [p475_w3_5] at h
  exact (congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h).symm

theorem p475_v3_5_2 : p475_v 3 5 2 = 31 := by
  have h := p475_w3_eq 5
  rw [p475_w3_5] at h
  exact (congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) h).symm

theorem p475_alg3 {R : Type} [CommRing R] (x s00 s01 s02 s10 s11 s12 s20 s21 s22 : R)
    (h00 : s00 = 70 + x * (s00 + s01 + s02))
    (h01 : s01 = 56 + x * (s00 + s01))
    (h02 : s02 = 31 + x * (s00))
    (h10 : s10 = 490 + x * (s10 + s00 + (s11 + s01) + (s12 + s02)))
    (h11 : s11 = 392 + x * (s10 + s00 + (s11 + s01)))
    (h12 : s12 = 217 + x * (s10 + s00))
    (h20 : s20 = 1470 + x * (s20 + s10 + (s21 + s11) + (s22 + s12)))
    (h21 : s21 = 1176 + x * (s20 + s10 + (s21 + s11)))
    (h22 : s22 = 651 + x * (s20 + s10))
    : (s20 + s21 + s22) * (1 - 2 * x - x ^ 2 + x ^ 3) ^ 3 =
      3297 - 9898 * x - 1083 * x ^ 2 + 20937 * x ^ 3 - 4037 * x ^ 4 - 13536 * x ^ 5 + 3996 * x ^ 6 + 2840 * x ^ 7 - 1050 * x ^ 8 := by
  linear_combination (6 * x ^ 2 + 6 * x ^ 3 - 12 * x ^ 4 + 4 * x ^ 5 - 3 * x ^ 6 + 3 * x ^ 7 - x ^ 8) * h00 + (5 * x ^ 2 + 3 * x ^ 3
    - 3 * x ^ 4 - 8 * x ^ 5 + 6 * x ^ 6) * h01 + (3 * x ^ 2 + 3 * x ^ 4 - 11 * x ^ 5 + 9 * x ^ 6 - 3 * x ^ 7) * h02
    + (3 * x - 6 * x ^ 2 - 3 * x ^ 3 + x ^ 4 + 5 * x ^ 5 - 3 * x ^ 7 + x ^ 8) * h10 + (2 * x - 2 * x ^ 2 - 9 * x ^ 3
    + 6 * x ^ 4 + 5 * x ^ 5 - 3 * x ^ 6) * h11 + (x - 9 * x ^ 3 + 9 * x ^ 4 + 2 * x ^ 5 - 6 * x ^ 6 + 2 * x ^ 7) * h12
    + (1 - 3 * x - 3 * x ^ 2 + 12 * x ^ 3 + x ^ 4 - 11 * x ^ 5 + 2 * x ^ 6 + 3 * x ^ 7 - x ^ 8) * h20 + (1 - 4 * x
    + 2 * x ^ 2 + 6 * x ^ 3 - 3 * x ^ 4 - 2 * x ^ 5 + x ^ 6) * h21 + (1 - 5 * x + 6 * x ^ 2 + 4 * x ^ 3 - 9 * x ^ 4
    + x ^ 5 + 3 * x ^ 6 - x ^ 7) * h22

theorem p475_block3 : (p475_S 3 2 0 + p475_S 3 2 1 + p475_S 3 2 2) *
      (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) ^ 3 =
      3297 - 9898 * PowerSeries.X - 1083 * PowerSeries.X ^ 2 + 20937 * PowerSeries.X ^ 3 - 4037 * PowerSeries.X ^ 4
        - 13536 * PowerSeries.X ^ 5 + 3996 * PowerSeries.X ^ 6 + 2840 * PowerSeries.X ^ 7 - 1050 * PowerSeries.X ^ 8 := by
  refine p475_alg3 PowerSeries.X (p475_S 3 0 0) (p475_S 3 0 1) (p475_S 3 0 2) (p475_S 3 1 0)
    (p475_S 3 1 1) (p475_S 3 1 2) (p475_S 3 2 0) (p475_S 3 2 1) (p475_S 3 2 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have h0 := p475_S_zero 3 0 3 70 rfl (by rw [p475_v3_5_0]; rfl)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_zero 3 1 2 56 rfl (by rw [p475_v3_5_1]; rfl)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_zero 3 2 1 31 rfl (by rw [p475_v3_5_2]; rfl)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_succ 3 0 1 0 3 490 rfl rfl (by rw [p475_v3_5_0]; decide)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_succ 3 0 1 1 2 392 rfl rfl (by rw [p475_v3_5_1]; decide)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_succ 3 0 1 2 1 217 rfl rfl (by rw [p475_v3_5_2]; decide)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_succ 3 1 2 0 3 1470 rfl rfl (by rw [p475_v3_5_0]; decide)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_succ 3 1 2 1 2 1176 rfl rfl (by rw [p475_v3_5_1]; decide)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_succ 3 1 2 2 1 651 rfl rfl (by rw [p475_v3_5_2]; decide)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0

theorem p475_w4_5 : p475_w4 5 = (246, 216, 160, 85) := by decide

theorem p475_v4_5_0 : p475_v 4 5 0 = 246 := by
  have h := p475_w4_eq 5
  rw [p475_w4_5] at h
  exact (congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.1) h).symm

theorem p475_v4_5_1 : p475_v 4 5 1 = 216 := by
  have h := p475_w4_eq 5
  rw [p475_w4_5] at h
  exact (congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) h).symm

theorem p475_v4_5_2 : p475_v 4 5 2 = 160 := by
  have h := p475_w4_eq 5
  rw [p475_w4_5] at h
  exact (congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1) h).symm

theorem p475_v4_5_3 : p475_v 4 5 3 = 85 := by
  have h := p475_w4_eq 5
  rw [p475_w4_5] at h
  exact (congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2) h).symm

theorem p475_alg4 {R : Type} [CommRing R] (x s00 s01 s02 s03 s10 s11 s12 s13 : R)
    (h00 : s00 = 246 + x * (s00 + s01 + s02 + s03))
    (h01 : s01 = 216 + x * (s00 + s01 + s02))
    (h02 : s02 = 160 + x * (s00 + s01))
    (h03 : s03 = 85 + x * (s00))
    (h10 : s10 = 1722 + x * (s10 + s00 + (s11 + s01) + (s12 + s02) + (s13 + s03)))
    (h11 : s11 = 1512 + x * (s10 + s00 + (s11 + s01) + (s12 + s02)))
    (h12 : s12 = 1120 + x * (s10 + s00 + (s11 + s01)))
    (h13 : s13 = 595 + x * (s10 + s00))
    : (s10 + s11 + s12 + s13) * (1 - 2 * x - 3 * x ^ 2 + x ^ 3 + x ^ 4) ^ 2 =
      4949 - 3500 * x - 22306 * x ^ 2 - 5550 * x ^ 3 + 16615 * x ^ 4 + 6410 * x ^ 5 - 3377 * x ^ 6 - 1476 * x ^ 7 := by
  linear_combination (4 * x + 4 * x ^ 2 + 2 * x ^ 3 - 4 * x ^ 4 - 2 * x ^ 5 + 2 * x ^ 6 + x ^ 7) * h00 + (3 * x + 6 * x ^ 2 - 6 * x ^ 4
    - 3 * x ^ 5) * h01 + (2 * x + 6 * x ^ 2 - 3 * x ^ 3 - 4 * x ^ 4) * h02 + (x + 4 * x ^ 2 - 4 * x ^ 3 - 2 * x ^ 4
    + 4 * x ^ 5 + 2 * x ^ 6) * h03 + (1 - 8 * x ^ 2 - 4 * x ^ 3 + 8 * x ^ 4 + 4 * x ^ 5 - 2 * x ^ 6 - x ^ 7) * h10
    + (1 - x - 5 * x ^ 2 - 2 * x ^ 3 + 2 * x ^ 4 + x ^ 5) * h11 + (1 - 2 * x - 3 * x ^ 2 + x ^ 3 + x ^ 4) * h12 + (1
    - 3 * x - 2 * x ^ 2 + 6 * x ^ 3 + 3 * x ^ 4 - 2 * x ^ 5 - x ^ 6) * h13

theorem p475_block4 : (p475_S 4 1 0 + p475_S 4 1 1 + p475_S 4 1 2 + p475_S 4 1 3) *
      (1 - 2 * PowerSeries.X - 3 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4) ^ 2 =
      4949 - 3500 * PowerSeries.X - 22306 * PowerSeries.X ^ 2 - 5550 * PowerSeries.X ^ 3 + 16615 * PowerSeries.X ^ 4
        + 6410 * PowerSeries.X ^ 5 - 3377 * PowerSeries.X ^ 6 - 1476 * PowerSeries.X ^ 7 := by
  refine p475_alg4 PowerSeries.X (p475_S 4 0 0) (p475_S 4 0 1) (p475_S 4 0 2) (p475_S 4 0 3)
    (p475_S 4 1 0) (p475_S 4 1 1) (p475_S 4 1 2) (p475_S 4 1 3)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have h0 := p475_S_zero 4 0 4 246 rfl (by rw [p475_v4_5_0]; rfl)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_zero 4 1 3 216 rfl (by rw [p475_v4_5_1]; rfl)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_zero 4 2 2 160 rfl (by rw [p475_v4_5_2]; rfl)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_zero 4 3 1 85 rfl (by rw [p475_v4_5_3]; rfl)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_succ 4 0 1 0 4 1722 rfl rfl (by rw [p475_v4_5_0]; decide)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_succ 4 0 1 1 3 1512 rfl rfl (by rw [p475_v4_5_1]; decide)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_succ 4 0 1 2 2 1120 rfl rfl (by rw [p475_v4_5_2]; decide)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_succ 4 0 1 3 1 595 rfl rfl (by rw [p475_v4_5_3]; decide)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0

theorem p475_w5_5 : p475_w5 5 = (671, 616, 511, 365, 190) := by decide

theorem p475_v5_5_0 : p475_v 5 5 0 = 671 := by
  have h := p475_w5_eq 5
  rw [p475_w5_5] at h
  exact (congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1) h).symm

theorem p475_v5_5_1 : p475_v 5 5 1 = 616 := by
  have h := p475_w5_eq 5
  rw [p475_w5_5] at h
  exact (congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) h).symm

theorem p475_v5_5_2 : p475_v 5 5 2 = 511 := by
  have h := p475_w5_eq 5
  rw [p475_w5_5] at h
  exact (congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) h).symm

theorem p475_v5_5_3 : p475_v 5 5 3 = 365 := by
  have h := p475_w5_eq 5
  rw [p475_w5_5] at h
  exact (congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1) h).symm

theorem p475_v5_5_4 : p475_v 5 5 4 = 190 := by
  have h := p475_w5_eq 5
  rw [p475_w5_5] at h
  exact (congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2) h).symm

theorem p475_alg5 {R : Type} [CommRing R] (x s00 s01 s02 s03 s04 : R)
    (h00 : s00 = 671 + x * (s00 + s01 + s02 + s03 + s04))
    (h01 : s01 = 616 + x * (s00 + s01 + s02 + s03))
    (h02 : s02 = 511 + x * (s00 + s01 + s02))
    (h03 : s03 = 365 + x * (s00 + s01))
    (h04 : s04 = 190 + x * (s00))
    : (s00 + s01 + s02 + s03 + s04) * (1 - 3 * x - 3 * x ^ 2 + 4 * x ^ 3 + x ^ 4 - x ^ 5) =
      2353 + 1213 * x - 2819 * x ^ 2 - 481 * x ^ 3 + 671 * x ^ 4 := by
  linear_combination (1 + 2 * x - 3 * x ^ 2 - x ^ 3 + x ^ 4) * h00 + (1 + x - x ^ 2) * h01 + (1) * h02 + (1 - x) * h03 + (1 - 2 * x
    - x ^ 2 + x ^ 3) * h04

theorem p475_block5 : (p475_S 5 0 0 + p475_S 5 0 1 + p475_S 5 0 2 + p475_S 5 0 3 + p475_S 5 0 4) *
      (1 - 3 * PowerSeries.X - 3 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4 - PowerSeries.X ^ 5) =
      2353 + 1213 * PowerSeries.X - 2819 * PowerSeries.X ^ 2 - 481 * PowerSeries.X ^ 3 + 671 * PowerSeries.X ^ 4 := by
  refine p475_alg5 PowerSeries.X (p475_S 5 0 0) (p475_S 5 0 1)
    (p475_S 5 0 2) (p475_S 5 0 3) (p475_S 5 0 4)
    ?_ ?_ ?_ ?_ ?_
  · have h0 := p475_S_zero 5 0 5 671 rfl (by rw [p475_v5_5_0]; rfl)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_zero 5 1 4 616 rfl (by rw [p475_v5_5_1]; rfl)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_zero 5 2 3 511 rfl (by rw [p475_v5_5_2]; rfl)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_zero 5 3 2 365 rfl (by rw [p475_v5_5_3]; rfl)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0
  · have h0 := p475_S_zero 5 4 1 190 rfl (by rw [p475_v5_5_4]; rfl)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_ofNat] using h0

theorem p475_F_eq : (PowerSeries.mk fun n => (T (n + 6) 4 : ℤ)) =
    (p475_S 5 0 0 + p475_S 5 0 1 + p475_S 5 0 2 + p475_S 5 0 3 + p475_S 5 0 4) - (p475_S 4 1 0 + p475_S 4 1 1 + p475_S 4 1 2
      + p475_S 4 1 3) + (p475_S 3 2 0 + p475_S 3 2 1 + p475_S 3 2 2) - (p475_S 2 3 0 + p475_S 2 3 1) + (p475_S 1 4 0) := by
  ext n
  rw [PowerSeries.coeff_mk, show T (n + 6) 4 = T (n + 5 + 1) 4 from rfl, p475_formula (n + 5),
    show n + 5 + 2 = n + 7 from rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, p475_Om, p475_S, map_add, map_sub, PowerSeries.coeff_mk,
    Nat.cast_add, zero_add]
  ring

theorem p475_alg_fin {R : Type} [CommRing R] (x b1 b2 b3 b4 b5 : R)
    (h1 : b1 * (1 - x) ^ 5 =
      35 - 105 * x + 126 * x ^ 2 - 70 * x ^ 3 + 15 * x ^ 4)
    (h2 : b2 * (1 - x - x ^ 2) ^ 4 =
      735 - 1036 * x - 1526 * x ^ 2 + 1888 * x ^ 3 + 1837 * x ^ 4 - 860 * x ^ 5 - 1120 * x ^ 6 - 260 * x ^ 7)
    (h3 : b3 * (1 - 2 * x - x ^ 2 + x ^ 3) ^ 3 =
      3297 - 9898 * x - 1083 * x ^ 2 + 20937 * x ^ 3 - 4037 * x ^ 4 - 13536 * x ^ 5 + 3996 * x ^ 6 + 2840 * x ^ 7 - 1050 * x ^ 8)
    (h4 : b4 * (1 - 2 * x - 3 * x ^ 2 + x ^ 3 + x ^ 4) ^ 2 =
      4949 - 3500 * x - 22306 * x ^ 2 - 5550 * x ^ 3 + 16615 * x ^ 4 + 6410 * x ^ 5 - 3377 * x ^ 6 - 1476 * x ^ 7)
    (h5 : b5 * (1 - 3 * x - 3 * x ^ 2 + 4 * x ^ 3 + x ^ 4 - x ^ 5) =
      2353 + 1213 * x - 2819 * x ^ 2 - 481 * x ^ 3 + 671 * x ^ 4)
    : (b5 - b4 + b3 - b2 + b1) *
      ((1 - x) ^ 5 * (1 - x - x ^ 2) ^ 4 * (1 - 2 * x - x ^ 2 + x ^ 3) ^ 3 * (1 - 2 * x - 3 * x ^ 2 + x ^ 3 + x ^ 4) ^ 2 * (1 - 3 * x - 3 * x ^ 2 + 4 * x ^ 3 + x ^ 4 - x ^ 5)) =
      1 + 4 * x - 31 * x ^ 2 - 67 * x ^ 3 + 348 * x ^ 4 + 418 * x ^ 5 - 1893 * x ^ 6 - 1084 * x ^ 7 + 4326 * x ^ 8 + 4295 * x ^ 9
        - 7680 * x ^ 10 - 9172 * x ^ 11 + 9104 * x ^ 12 + 11627 * x ^ 13 - 5483 * x ^ 14 - 10773 * x ^ 15 + 1108 * x ^ 16
        + 7255 * x ^ 17 + 315 * x ^ 18 - 3085 * x ^ 19 - 228 * x ^ 20 + 669 * x ^ 21 + 102 * x ^ 22 - 23 * x ^ 23 - 45 * x ^ 24
        - 16 * x ^ 25 + 11 * x ^ 26 + 2 * x ^ 27 - x ^ 28 := by
  linear_combination ((1 - x) ^ 5 * (1 - x - x ^ 2) ^ 4 * (1 - 2 * x - x ^ 2 + x ^ 3) ^ 3 * (1 - 2 * x - 3 * x ^ 2 + x ^ 3 + x ^ 4) ^ 2) * h5
    - ((1 - x) ^ 5 * (1 - x - x ^ 2) ^ 4 * (1 - 2 * x - x ^ 2 + x ^ 3) ^ 3 * (1 - 3 * x - 3 * x ^ 2 + 4 * x ^ 3 + x ^ 4 - x ^ 5)) * h4
    + ((1 - x) ^ 5 * (1 - x - x ^ 2) ^ 4 * (1 - 2 * x - 3 * x ^ 2 + x ^ 3 + x ^ 4) ^ 2 * (1 - 3 * x - 3 * x ^ 2 + 4 * x ^ 3 + x ^ 4 - x ^ 5)) * h3
    - ((1 - x) ^ 5 * (1 - 2 * x - x ^ 2 + x ^ 3) ^ 3 * (1 - 2 * x - 3 * x ^ 2 + x ^ 3 + x ^ 4) ^ 2 * (1 - 3 * x - 3 * x ^ 2 + 4 * x ^ 3 + x ^ 4 - x ^ 5)) * h2
    + ((1 - x - x ^ 2) ^ 4 * (1 - 2 * x - x ^ 2 + x ^ 3) ^ 3 * (1 - 2 * x - 3 * x ^ 2 + x ^ 3 + x ^ 4) ^ 2 * (1 - 3 * x - 3 * x ^ 2 + 4 * x ^ 3 + x ^ 4 - x ^ 5)) * h1

theorem p475_gf : ((PowerSeries.mk fun n => (T (n + 6) 4 : ℤ)) *
        ((1 - PowerSeries.X) ^ 5 * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 4 *
          (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) ^ 3 *
          (1 - 2 * PowerSeries.X - 3 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4) ^ 2 *
          (1 - 3 * PowerSeries.X - 3 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4
            - PowerSeries.X ^ 5)) =
      1 + 4 * PowerSeries.X - 31 * PowerSeries.X ^ 2 - 67 * PowerSeries.X ^ 3 + 348 * PowerSeries.X ^ 4
        + 418 * PowerSeries.X ^ 5 - 1893 * PowerSeries.X ^ 6 - 1084 * PowerSeries.X ^ 7
        + 4326 * PowerSeries.X ^ 8 + 4295 * PowerSeries.X ^ 9 - 7680 * PowerSeries.X ^ 10
        - 9172 * PowerSeries.X ^ 11 + 9104 * PowerSeries.X ^ 12 + 11627 * PowerSeries.X ^ 13
        - 5483 * PowerSeries.X ^ 14 - 10773 * PowerSeries.X ^ 15 + 1108 * PowerSeries.X ^ 16
        + 7255 * PowerSeries.X ^ 17 + 315 * PowerSeries.X ^ 18 - 3085 * PowerSeries.X ^ 19
        - 228 * PowerSeries.X ^ 20 + 669 * PowerSeries.X ^ 21 + 102 * PowerSeries.X ^ 22
        - 23 * PowerSeries.X ^ 23 - 45 * PowerSeries.X ^ 24 - 16 * PowerSeries.X ^ 25
        + 11 * PowerSeries.X ^ 26 + 2 * PowerSeries.X ^ 27 - PowerSeries.X ^ 28) := by
  rw [p475_F_eq]
  exact p475_alg_fin PowerSeries.X _ _ _ _ _ p475_block1 p475_block2 p475_block3 p475_block4 p475_block5

end OeisA205494Corrected

open OMA.S_oeis_a205494 OeisA205494Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a205494.main := by
  refine ⟨rfl, p475_gf, ?_, ?_⟩
  · intro n hn
    have h := p475_Tc_eq (n + 5)
    have key : ∀ k, k < 20 → (a k : ℤ) = p475_Tc (k + 5) := by decide +kernel
    have h3 : (a n : ℤ) = (T (n + 6) 4 : ℤ) := (key n hn).trans h.symm
    exact_mod_cast h3
  · intro h0
    have h := p475_Tc_eq 25
    have key : (a 20 : ℤ) ≠ p475_Tc 25 := by decide +kernel
    apply key
    rw [← h, h0]
