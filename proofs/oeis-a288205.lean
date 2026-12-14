import OMAStatements.S_oeis_a288205

import Mathlib

/-!
# OEIS A288205: a(n) = sum_{k=1..n} (4 - A036987(k-1))

The limit word is a concatenation of the blocks 001 and 0001; the rewriting pass acts on the block sequence, which is
the sequence A036987 (1 at the indices 2^j - 1), so the n-th letter 1 ends the n-th block.
-/

namespace A288205Corrected
open OMA.S_oeis_a288205

theorem p85_ltpow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

theorem p85_A_le (m : ℕ) : A036987 m ≤ 1 := by
  unfold A036987
  split_ifs <;> omega

theorem p85_A0 : A036987 0 = 1 := by decide

theorem p85_A1 : A036987 1 = 1 := by decide

theorem p85_A_even (q : ℕ) : A036987 (2 * q + 2) = 0 := by
  unfold A036987
  rw [if_neg]
  rintro ⟨e, -, he⟩
  rcases e with _ | e
  · simp at he
  · rw [pow_succ] at he
    omega

theorem p85_A_odd (q : ℕ) : A036987 (2 * q + 3) = A036987 (q + 1) := by
  unfold A036987
  have hiff : (∃ e < 2 * q + 3 + 1, 2 * q + 3 + 1 = 2 ^ e) ↔ (∃ e < q + 1 + 1, q + 1 + 1 = 2 ^ e) := by
    constructor
    · rintro ⟨e, -, he⟩
      rcases e with _ | e
      · simp at he
      · rw [pow_succ] at he
        have := p85_ltpow e
        exact ⟨e, by omega, by omega⟩
    · rintro ⟨e, he1, he⟩
      exact ⟨e + 1, by omega, by rw [pow_succ]; omega⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.1 h1) h2
  · exact absurd (hiff.2 h2) h1
  · rfl

def p85blk (v : ℕ) : List ℕ := if v = 1 then [0, 0, 1] else [0, 0, 0, 1]

def p85enc (V : List ℕ) : List ℕ := V.flatMap p85blk

def p85F (v : ℕ) : List ℕ := [0, 0, 1] ++ p85blk v ++ [0]

def p85E : List ℕ → List ℕ
  | [] => []
  | v :: u => 0 :: v :: p85E u

def p85D : List ℕ → List ℕ
  | [] => []
  | v :: u => 1 :: v :: p85E u

theorem p85_enc_nil : p85enc [] = [] := by simp [p85enc]

theorem p85_enc_cons (v : ℕ) (V : List ℕ) : p85enc (v :: V) = p85blk v ++ p85enc V := by
  simp [p85enc]

theorem p85_enc_app (U V : List ℕ) : p85enc (U ++ V) = p85enc U ++ p85enc V := by
  simp [p85enc]

theorem p85_blk_len (v : ℕ) : (p85blk v).length = if v = 1 then 3 else 4 := by
  unfold p85blk
  split_ifs <;> rfl

theorem p85_blk_one (v i : ℕ) (hi : i < (p85blk v).length) :
    (p85blk v)[i]? = some 1 ↔ i + 1 = (p85blk v).length := by
  unfold p85blk at hi ⊢
  split_ifs at hi ⊢
  · simp at hi
    interval_cases i <;> simp
  · simp at hi
    interval_cases i <;> simp

theorem p85_sr_blk (v : ℕ) (T : List ℕ) : sr (p85blk v ++ T) = p85F v ++ sr T := by
  unfold p85F p85blk
  split_ifs
  · rfl
  · rfl

theorem p85_sr_enc (V T : List ℕ) : sr (p85enc V ++ T) = V.flatMap p85F ++ sr T := by
  induction V with
  | nil => simp [p85enc]
  | cons v V ih =>
    rw [p85_enc_cons, List.append_assoc, p85_sr_blk, ih, List.flatMap_cons, List.append_assoc]

theorem p85_shift (u : List ℕ) : 0 :: u.flatMap p85F = p85enc (p85E u) ++ [0] := by
  induction u with
  | nil => simp [p85enc, p85E]
  | cons v u ih =>
    have hb0 : p85blk 0 = [0, 0, 0, 1] := rfl
    calc 0 :: (v :: u).flatMap p85F = [0, 0, 0, 1] ++ p85blk v ++ (0 :: u.flatMap p85F) := by
          simp [p85F]
      _ = p85enc (p85E (v :: u)) ++ [0] := by
          rw [ih]
          simp [p85E, p85_enc_cons, hb0]

theorem p85_img (v : ℕ) (u : List ℕ) :
    (v :: u).flatMap p85F = p85enc (p85D (v :: u)) ++ [0] := by
  have hb1 : p85blk 1 = [0, 0, 1] := rfl
  calc (v :: u).flatMap p85F = [0, 0, 1] ++ p85blk v ++ (0 :: u.flatMap p85F) := by
        simp [p85F]
    _ = p85enc (p85D (v :: u)) ++ [0] := by
        rw [p85_shift]
        simp [p85D, p85_enc_cons, hb1]

theorem p85_step1 (v : ℕ) (u : List ℕ) :
    sr (p85enc (v :: u) ++ [0]) = p85enc (p85D (v :: u)) ++ [0, 0] := by
  rw [p85_sr_enc, p85_img]
  have h : sr [0] = [0] := rfl
  rw [h]
  simp

theorem p85_step2 (v : ℕ) (u : List ℕ) :
    sr (p85enc (v :: u) ++ [0, 0]) = p85enc (p85D (v :: u) ++ [0]) ++ [0] := by
  rw [p85_sr_enc, p85_img, p85_enc_app]
  have h : sr [0, 0] = [0, 0, 1, 0] := rfl
  have h0 : p85enc [0] = [0, 0, 0, 1] := rfl
  rw [h, h0]
  simp

theorem p85_E_len (u : List ℕ) : (p85E u).length = 2 * u.length := by
  induction u with
  | nil => simp [p85E]
  | cons v u ih => simp [p85E, ih]; ring

theorem p85_E_get (u : List ℕ) : ∀ i : ℕ,
    (p85E u)[2 * i]? = (u[i]?).map (fun _ => 0) ∧ (p85E u)[2 * i + 1]? = u[i]? := by
  induction u with
  | nil => intro i; simp [p85E]
  | cons v u ih =>
    intro i
    cases i with
    | zero => simp [p85E]
    | succ i =>
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring]
      simp only [p85E, List.getElem?_cons_succ]
      exact ih i

def p85Ag (V : List ℕ) : Prop := ∀ i, i < V.length → V[i]? = some (A036987 i)

theorem p85_Ag_D (v : ℕ) (u : List ℕ) (h : p85Ag (v :: u)) : p85Ag (p85D (v :: u)) := by
  intro j hj
  simp only [p85D, List.length_cons, p85_E_len] at hj ⊢
  rcases j with _ | _ | k
  · simp [p85_A0]
  · have h0 := h 0 (by simp)
    simp [p85_A0] at h0
    simp [h0, p85_A1]
  · obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [List.getElem?_cons_succ, List.getElem?_cons_succ, (p85_E_get u q).1,
        List.getElem?_eq_getElem (by omega), show 2 * q + 1 + 1 = 2 * q + 2 by ring, p85_A_even]
      simp
    · rw [List.getElem?_cons_succ, List.getElem?_cons_succ, (p85_E_get u q).2,
        show 2 * q + 1 + 1 + 1 = 2 * q + 3 by ring, p85_A_odd]
      have hq := h (q + 1) (by simp; omega)
      rw [List.getElem?_cons_succ] at hq
      exact hq

theorem p85_Ag_app (V : List ℕ) (h : p85Ag V) (q : ℕ) (hq : V.length = 2 * q + 2) :
    p85Ag (V ++ [0]) := by
  intro i hi
  simp only [List.length_append, List.length_cons, List.length_nil] at hi
  rcases Nat.lt_or_ge i V.length with h1 | h1
  · rw [List.getElem?_append_left h1]
    exact h i h1
  · have hi' : i = V.length := by omega
    rw [List.getElem?_append_right h1, hi', Nat.sub_self, hq, p85_A_even]
    rfl

theorem p85_inv (t : ℕ) : ∃ V T, sr^[t + 1] [0, 0] = p85enc V ++ T ∧ (T = [0] ∨ T = [0, 0]) ∧
    p85Ag V ∧ t + 1 ≤ V.length := by
  induction t with
  | zero =>
    refine ⟨[1], [0], rfl, Or.inl rfl, ?_, by simp⟩
    intro i hi
    simp at hi
    subst hi
    simp [p85_A0]
  | succ t ih =>
    obtain ⟨V, T, hw, hT, hA, hl⟩ := ih
    obtain ⟨v, u, rfl⟩ : ∃ v u, V = v :: u := by
      cases V with
      | nil => simp at hl
      | cons v u => exact ⟨v, u, rfl⟩
    rw [Function.iterate_succ_apply', hw]
    have hlD : (p85D (v :: u)).length = 2 * u.length + 2 := by
      simp [p85D, p85_E_len]
    simp only [List.length_cons] at hl
    rcases hT with rfl | rfl
    · exact ⟨p85D (v :: u), [0, 0], p85_step1 v u, Or.inr rfl, p85_Ag_D v u hA, by omega⟩
    · refine ⟨p85D (v :: u) ++ [0], [0], p85_step2 v u, Or.inl rfl,
        p85_Ag_app _ (p85_Ag_D v u hA) u.length hlD, ?_⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

def p85P (m : ℕ) : List ℕ := (List.range m).map A036987

theorem p85_P_len (m : ℕ) : (p85P m).length = m := by simp [p85P]

theorem p85_Ag_eq (V : List ℕ) (h : p85Ag V) : V = p85P V.length := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < V.length
  · rw [h i hi]
    simp [p85P, List.getElem?_range hi]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [p85_P_len]; omega)]

theorem p85_P_add (m d : ℕ) :
    p85P (m + d) = p85P m ++ (List.range d).map (fun k => A036987 (m + k)) := by
  simp [p85P, List.range_add, Function.comp_def]

theorem p85_take (j m : ℕ) (h : j + 1 ≤ m) : (p85P m).take (j + 1) = p85P (j + 1) := by
  unfold p85P
  rw [← List.map_take, List.take_range, min_eq_left h]

def p85c (m : ℕ) : ℕ := (p85enc (p85P m)).length

theorem p85_c_zero : p85c 0 = 0 := by simp [p85c, p85P, p85enc]

theorem p85_c_succ (m : ℕ) : p85c (m + 1) = p85c m + (4 - A036987 m) := by
  unfold p85c p85P
  rw [List.range_succ, List.map_append, p85_enc_app, List.length_append]
  simp only [List.map_cons, List.map_nil, p85_enc_cons, p85_enc_nil, List.append_nil, p85_blk_len]
  have := p85_A_le m
  split_ifs with h <;> omega

theorem p85_c_ge (m : ℕ) : 3 * m ≤ p85c m := by
  induction m with
  | zero => simp [p85_c_zero]
  | succ m ih => rw [p85_c_succ]; have := p85_A_le m; omega

theorem p85_c_mono (m d : ℕ) : p85c m + 3 * d ≤ p85c (m + d) := by
  induction d with
  | zero => simp
  | succ d ih => rw [← Nat.add_assoc, p85_c_succ]; have := p85_A_le (m + d); omega

theorem p85_one (V : List ℕ) : ∀ i : ℕ, (p85enc V)[i]? = some 1 ↔
    ∃ j < V.length, i + 1 = (p85enc (V.take (j + 1))).length := by
  induction V with
  | nil => intro i; simp [p85enc]
  | cons v V ih =>
    intro i
    rw [p85_enc_cons]
    have key : ∀ j : ℕ, (p85enc ((v :: V).take (j + 1 + 1))).length =
        (p85blk v).length + (p85enc (V.take (j + 1))).length := by
      intro j
      rw [List.take_succ_cons, p85_enc_cons, List.length_append]
    have k0 : (p85enc ((v :: V).take (0 + 1))).length = (p85blk v).length := by
      simp [p85enc]
    by_cases hi : i < (p85blk v).length
    · rw [List.getElem?_append_left hi, p85_blk_one v i hi]
      constructor
      · intro he
        exact ⟨0, by simp, by rw [k0]; exact he⟩
      · rintro ⟨j, -, hj⟩
        rcases j with _ | j
        · rw [k0] at hj
          exact hj
        · rw [key] at hj
          omega
    · push Not at hi
      rw [List.getElem?_append_right hi, ih]
      constructor
      · rintro ⟨j, hj, he⟩
        exact ⟨j + 1, by simp; omega, by rw [key]; omega⟩
      · rintro ⟨j, hj, he⟩
        rcases j with _ | j
        · rw [k0] at he
          omega
        · rw [key] at he
          exact ⟨j, by simp at hj; omega, by omega⟩

theorem p85_word (M i : ℕ) (hM : i + 1 ≤ M) :
    (sr^[M] [0, 0])[i]? = (p85enc (p85P (i + 1)))[i]? := by
  obtain ⟨V, T, hw, -, hA, hl⟩ := p85_inv (M - 1)
  rw [show M = M - 1 + 1 by omega, hw, p85_Ag_eq V hA,
    show V.length = (i + 1) + (V.length - (i + 1)) by omega, p85_P_add, p85_enc_app,
    List.append_assoc, List.getElem?_append_left]
  have := p85_c_ge (i + 1)
  unfold p85c at this
  omega

theorem p85_isOne (i : ℕ) : IsOne i ↔ (p85enc (p85P (i + 1)))[i]? = some 1 := by
  constructor
  · rintro ⟨N, hN⟩
    have h := hN (max N (i + 1)) (le_max_left _ _)
    rwa [p85_word _ _ (le_max_right _ _)] at h
  · intro h
    exact ⟨i + 1, fun M hM => by rw [p85_word M i hM]; exact h⟩

theorem p85_isOne' (i : ℕ) : IsOne i ↔ ∃ j, i + 1 = p85c (j + 1) := by
  rw [p85_isOne, p85_one, p85_P_len]
  constructor
  · rintro ⟨j, hj, he⟩
    refine ⟨j, ?_⟩
    rw [he, p85_take j (i + 1) (by omega)]
    rfl
  · rintro ⟨j, he⟩
    have := p85_c_ge (j + 1)
    refine ⟨j, by omega, ?_⟩
    rw [p85_take j (i + 1) (by omega)]
    exact he

theorem p85_cnt1 (P : ℕ → Prop) [DecidablePred P] (g : ℕ) (hg : 1 ≤ g)
    (h : ∀ k, k < g → (P k ↔ k + 1 = g)) : Nat.count P g = 1 := by
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  rw [Nat.count_succ, if_pos ((h g' (by omega)).2 rfl)]
  have h0 : Nat.count P g' = 0 := by
    rw [Nat.count_iff_forall_not]
    intro m hm hP
    have := (h m (by omega)).1 hP
    omega
  rw [h0]

theorem p85_count [DecidablePred IsOne] (m : ℕ) : Nat.count IsOne (p85c m) = m := by
  induction m with
  | zero => rw [p85_c_zero, Nat.count_zero]
  | succ m ih =>
    rw [p85_c_succ, Nat.count_add, ih]
    have hA := p85_A_le m
    have hP : ∀ k, k < 4 - A036987 m → (IsOne (p85c m + k) ↔ k + 1 = 4 - A036987 m) := by
      intro k hk
      rw [p85_isOne']
      constructor
      · rintro ⟨j, hj⟩
        rcases lt_trichotomy j m with h | h | h
        · have := p85_c_mono (j + 1) (m - (j + 1))
          rw [show j + 1 + (m - (j + 1)) = m by omega] at this
          omega
        · subst h
          rw [p85_c_succ] at hj
          omega
        · have := p85_c_mono (m + 1 + 1) (j - (m + 1))
          rw [show m + 1 + 1 + (j - (m + 1)) = j + 1 by omega] at this
          have h1 := p85_c_succ (m + 1)
          have h2 := p85_c_succ m
          have := p85_A_le (m + 1)
          omega
      · intro hk1
        exact ⟨m, by rw [p85_c_succ]; omega⟩
    rw [p85_cnt1 _ _ (by omega) hP]

theorem p85_nth (j : ℕ) : Nat.nth IsOne j = p85c (j + 1) - 1 := by
  classical
  have hge := p85_c_ge (j + 1)
  have h1 : IsOne (p85c (j + 1) - 1) := (p85_isOne' _).2 ⟨j, by omega⟩
  have h2 : Nat.count IsOne (p85c (j + 1) - 1) = j := by
    have hc := p85_count (j + 1)
    rw [show p85c (j + 1) = p85c (j + 1) - 1 + 1 by omega, Nat.count_succ, if_pos h1] at hc
    omega
  have h3 := Nat.nth_count h1
  rw [h2] at h3
  exact h3

theorem p85_sum (n : ℕ) :
    (p85c n : ℤ) = ∑ k ∈ Finset.Icc 1 n, (4 - (A036987 (k - 1) : ℤ)) := by
  induction n with
  | zero => simp [p85_c_zero]
  | succ n ih =>
    rw [p85_c_succ, Finset.sum_Icc_succ_top (by omega), ← ih, Nat.add_sub_cancel]
    have := p85_A_le n
    omega

end A288205Corrected

open OMA.S_oeis_a288205 A288205Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a288205.main := by
  intro n hn
  rw [← p85_sum n]
  unfold a
  rw [p85_nth, show n - 1 + 1 = n by omega]
  have := p85_c_ge n
  omega
