import Mathlib

/-!
# Summing over roots of a simple Lie algebra and Deligne series (the classical types)

Source: https://mathoverflow.net/questions/437059 (Lelouch, 22 December 2022)
Credit: @sobrien032

“I wonder: what are the Lie algebras which admit a solution of $N$?”
The question proposes the coefficient $N=h^\vee+6$ in the listed Deligne types and asks
“if there are more, or how to prove that they are the only possibilities.”

Scope: `main` classifies the classical types A, B, C and D in their standard real root coordinates and
specifies N in each positive case, and states the identity with its constant for each exceptional type
(G₂: 10, F₄: 15, E₆: 18, E₇: 24, E₈: 36), in the realizations of Bourbaki, Lie VI, Planches V–IX: G₂ in the
zero-sum plane of ℝ³ with roots `±(e_i-e_j)`, `±(3e_i-(e_1+e_2+e_3))` and pairing one third of the dot
product; F₄ in ℝ⁴ (type B₄ and the 16 vectors `(±1/2)^4`); E₈ in ℝ⁸ (type D₈ and the 128 vectors
`(±1/2)^8` with an even number of minus signs); E₇ and E₆ as the roots of E₈ orthogonal to `e_7+e_8`,
resp. also to `e_6+e_8`. Weights are again the vectors of the span of the roots with integral coroot pairings.

`main` states that the quartic identity for every weight holds exactly for
`A₁`, `A₂`, and `D₄`, with the respective real constants 8, 9, and 12.

Conventions:
* The types are those of finite-dimensional complex simple Lie algebras. The identity
  depends only on their roots, weights and pairing, so the statement uses the
  standard Euclidean realizations of the classical root systems and their weights.
  Type `A` in `n` coordinates has rank `n-1` and lives on the zero-sum hyperplane.
  The other types have rank `n` in `n` coordinates. The bounds are `n ≥ 2` for
  `A`, `B`, and `C`, and `n ≥ 4` for `D`. The two coordinate realizations of
  the coincident types `B₂` and `C₂` are both included. The type `D₃=A₃` is
  covered by `A₃`, and the rank-one type by `A₁`.
* Write `e_i` for the coordinate vectors. The roots are `e_i-e_j` for distinct
  indices in `A`, all `±e_i±e_j` for unordered distinct pairs in `D`, and those
  of `D` together with `±e_i` in `B` or `±2e_i` in `C`. In the fourth-power
  sum for the signed pairs, each ordered pair contributes the plus and minus
  terms. The reversed order supplies the other two fourth powers for that pair.
  The `A` diagonal terms are zero. The two signs of each axial root contribute
  equally.
* The pairing is the usual dot product in `A`, `B`, and `D`, and half the dot
  product in `C`. These are the pairings from the question's Killing-form
  normalization, with long roots of squared length 2. In `C` the factor
  `1/16` applies to the raw quartic sum, and `1/2` to the squared norm.
* Weights are all elements of the weight lattice. For each root `α` the coroot
  pairing `2 (λ, α) / (α, α)` must be integral. Thus `A` requires zero sum and
  integral differences, `D` requires integral signed pairings, `B` also requires
  each doubled coordinate to be integral, and `C` requires integral coordinates
  which already imply integral signed pairings. The constant is a single real
  number for the entire lattice. For `A₁`, `A₂`, and `D₄` the stated constants
  equal `h^∨+6` since the dual Coxeter numbers are 2, 3, and 6.
* The motivating trace and quadratic identities are background. A formal
  Lie-algebra-to-root-system classification is outside this coordinate statement.

Corrected statement, following issue 271518: the five exceptional types G₂, F₄, E₆, E₇, E₈ were outside the
statement. `main` keeps the classical classification and adds, for each exceptional type, that the quartic
identity holds for all weights exactly with N = 10, 15, 18, 24, 36.
-/

namespace OMA.S_mo_437059

open scoped BigOperators

def Integral (x : ℝ) : Prop := ∃ z : ℤ, (z : ℝ) = x

def weightA {n : ℕ} (x : Fin n → ℝ) : Prop :=
  (∑ i, x i) = 0 ∧ ∀ i j, Integral (x i - x j)

def weightD {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ i j, i ≠ j → Integral (x i + x j) ∧ Integral (x i - x j)

def weightB {n : ℕ} (x : Fin n → ℝ) : Prop :=
  weightD x ∧ ∀ i, Integral (2 * x i)

def weightC {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ i, Integral (x i)

noncomputable def squaredNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, x i ^ 2

noncomputable def quarticA {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (x i - x j) ^ 4

noncomputable def quarticD {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else (x i + x j) ^ 4 + (x i - x j) ^ 4

noncomputable def quarticB {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  quarticD x + ∑ i, 2 * x i ^ 4

noncomputable def quarticC {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (quarticD x + ∑ i, 2 * (2 * x i) ^ 4) / 16

noncomputable def signSum {n : ℕ} (ε : Fin n → ℤˣ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ((ε i : ℤ) : ℝ) * x i

def firstCoords {n : ℕ} (k : ℕ) (x : Fin (n + k) → ℝ) : Fin n → ℝ :=
  fun i => x (Fin.castAdd k i)

def weightG2 (x : Fin 3 → ℝ) : Prop :=
  weightA x ∧ ∀ i, Integral ((3 * x i - ∑ j, x j) / 3)

noncomputable def quarticG2 (x : Fin 3 → ℝ) : ℝ :=
  (quarticA x + ∑ i, 2 * (3 * x i - ∑ j, x j) ^ 4) / 81

def weightF4 (x : Fin 4 → ℝ) : Prop :=
  weightB x ∧ ∀ ε : Fin 4 → ℤˣ, Integral (signSum ε x)

noncomputable def quarticF4 (x : Fin 4 → ℝ) : ℝ :=
  quarticB x + ∑ ε : Fin 4 → ℤˣ, (signSum ε x / 2) ^ 4

def weightE8 (x : Fin 8 → ℝ) : Prop :=
  weightD x ∧ ∀ ε : Fin 8 → ℤˣ, ∏ i, ε i = 1 → Integral (signSum ε x / 2)

noncomputable def quarticE8 (x : Fin 8 → ℝ) : ℝ :=
  quarticD x + ∑ ε : Fin 8 → ℤˣ, if ∏ i, ε i = 1 then (signSum ε x / 2) ^ 4 else 0

def weightE7 (x : Fin 8 → ℝ) : Prop :=
  x 6 + x 7 = 0 ∧ weightD (firstCoords 2 x) ∧ Integral (x 6 - x 7) ∧
    ∀ ε : Fin 6 → ℤˣ, ∏ i, ε i = -1 → Integral ((x 6 - x 7 + signSum ε (firstCoords 2 x)) / 2)

noncomputable def quarticE7 (x : Fin 8 → ℝ) : ℝ :=
  quarticD (firstCoords 2 x) + 2 * (x 6 - x 7) ^ 4 +
    ∑ ε : Fin 6 → ℤˣ,
      if ∏ i, ε i = -1 then 2 * ((x 6 - x 7 + signSum ε (firstCoords 2 x)) / 2) ^ 4 else 0

def weightE6 (x : Fin 8 → ℝ) : Prop :=
  x 6 + x 7 = 0 ∧ x 5 + x 7 = 0 ∧ weightD (firstCoords 3 x) ∧
    ∀ ε : Fin 5 → ℤˣ, ∏ i, ε i = 1 →
      Integral ((x 7 - x 6 - x 5 + signSum ε (firstCoords 3 x)) / 2)

noncomputable def quarticE6 (x : Fin 8 → ℝ) : ℝ :=
  quarticD (firstCoords 3 x) +
    ∑ ε : Fin 5 → ℤˣ,
      if ∏ i, ε i = 1 then 2 * ((x 7 - x 6 - x 5 + signSum ε (firstCoords 3 x)) / 2) ^ 4 else 0


theorem main :
    ((∀ n : ℕ, 2 ≤ n → ∀ N : ℝ,
      ((∀ x : Fin n → ℝ, weightA x → quarticA x = N * squaredNorm x ^ 2) ↔
        (n = 2 ∧ N = 8) ∨ (n = 3 ∧ N = 9)) ∧
      ¬ (∀ x : Fin n → ℝ, weightB x → quarticB x = N * squaredNorm x ^ 2) ∧
      ¬ (∀ x : Fin n → ℝ, weightC x → quarticC x = N * (squaredNorm x / 2) ^ 2)) ∧
    (∀ n : ℕ, 4 ≤ n → ∀ N : ℝ,
      (∀ x : Fin n → ℝ, weightD x → quarticD x = N * squaredNorm x ^ 2) ↔
        n = 4 ∧ N = 12)) ∧
    (∀ N : ℝ,
      (∀ x : Fin 3 → ℝ, weightG2 x → quarticG2 x = N * (squaredNorm x / 3) ^ 2) ↔ N = 10) ∧
    (∀ N : ℝ,
      (∀ x : Fin 4 → ℝ, weightF4 x → quarticF4 x = N * squaredNorm x ^ 2) ↔ N = 15) ∧
    (∀ N : ℝ,
      (∀ x : Fin 8 → ℝ, weightE6 x → quarticE6 x = N * squaredNorm x ^ 2) ↔ N = 18) ∧
    (∀ N : ℝ,
      (∀ x : Fin 8 → ℝ, weightE7 x → quarticE7 x = N * squaredNorm x ^ 2) ↔ N = 24) ∧
    (∀ N : ℝ,
      (∀ x : Fin 8 → ℝ, weightE8 x → quarticE8 x = N * squaredNorm x ^ 2) ↔ N = 36) := by
  sorry

end OMA.S_mo_437059
