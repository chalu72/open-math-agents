import Mathlib

/-!
Source: https://mathoverflow.net/questions/332434

Binary Hamming graphs in dimension 4m have an explicit resolving family
with 3m+1 landmarks (751 for dimension 1000). We group the bits in fours.
The extra landmark is all zero. In each block the three other landmarks
mark the fourth bit and two of the first three bits, skipping one in turn.

Corrected statement, following issue 235859: besides the family with 3m+1 landmarks, `main` now gives resolving
sets of the size the question asks about: for all m and d with d at most the sum of the binary digit sums of
1, ..., m there are m + 1 words of {0,1}^d whose Hamming distances determine every word, and in particular 253
landmarks for dimension 1000 (`Word 250`). The number 253 and the construction are from a comment by
ckpxgfnksd-max in that issue. The file now imports all of Mathlib (for `Nat.digits` and `hammingDist`).
-/
namespace OMA.S_mo_332434

abbrev Block := Fin 4 → Bool
abbrev Word (m : ℕ) := Fin m → Block

def differences (x y : Block) : ℕ := ∑ k, if x k = y k then 0 else 1

def distance {m : ℕ} (x y : Word m) : ℕ := ∑ i, differences (x i) (y i)

def mask (j : Fin 3) (k : Fin 4) : Bool := decide (k.val ≠ j.val)

def landmark {m : ℕ} (a : Option (Fin m × Fin 3)) : Word m :=
  match a with
  | none => fun _ _ => false
  | some (i, j) => fun b => if b = i then mask j else fun _ => false

theorem main :
    (∀ m : ℕ, Function.Injective (fun x : Word m =>
      fun a : Option (Fin m × Fin 3) => distance x (landmark a))) ∧
    (∀ m d : ℕ, d ≤ ∑ r ∈ Finset.Icc 1 m, (Nat.digits 2 r).sum →
      ∃ L : Fin (m + 1) → (Fin d → Bool),
        Function.Injective (fun x : Fin d → Bool => fun a : Fin (m + 1) => hammingDist x (L a))) ∧
    ∃ L : Fin 253 → Word 250, Function.Injective (fun x : Word 250 => fun a : Fin 253 => distance x (L a)) := by
  sorry

end OMA.S_mo_332434
