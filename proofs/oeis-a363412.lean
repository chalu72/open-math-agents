import OMAStatements.S_oeis_a363412

import Mathlib

/-!
# OEIS A363412: the three merged clauses and Bala's comment (i), v_2(a(n)) ~ n/2

Write s = √-3. A block of 8·2^m consecutive factors 1 + k·s equals 2^(4·2^m)·(x + 2^(m+2)·y·s) with x, y odd; as functions
of the block index, x and y change by multiples of 4 times the index difference, and this survives pairing neighbouring
blocks. Hence n/2 - 1 ≤ v_2(b n) ≤ n/2 + log2 n + 4 for n ≥ 1, which gives the limit 1/2. Reversing the order of the
factors gives n ∣ 2·b(n), so powers of an odd prime divide some term to any order. For p = 3 or p ≡ 5 (mod 6) the norms
1 + 3k² are prime to p and p cannot divide both b(pt) and b(pt+1); for p ≡ 1 (mod 6) every block of p consecutive
factors contains two whose product is divisible by p.
-/

namespace OeisA363412Corrected
open OMA.S_oeis_a363412

theorem zz_P_zero : P 0 = 1 := Finset.prod_range_zero _

theorem zz_P_succ (n : ℕ) : P (n + 1) = P n * factor (n + 1) := Finset.prod_range_succ _ n

theorem zz_re_succ (n : ℕ) :
    (P (n + 1)).re = (P n).re - 3 * ((n : ℤ) + 1) * (P n).im := by
  rw [zz_P_succ, Zsqrtd.re_mul]; simp only [factor]; push_cast; ring

theorem zz_im_succ (n : ℕ) :
    (P (n + 1)).im = (P n).im + ((n : ℤ) + 1) * (P n).re := by
  rw [zz_P_succ, Zsqrtd.im_mul]; simp only [factor]; push_cast; ring

/- 2-adic part: blocks of 8 * 2^m factors -/
def zzx (j : ℕ) : ℤ := (17311) + (1814832)*(j:ℤ)^1 + (24019728)*(j:ℤ)^2 + (135571968)*(j:ℤ)^3 + (409054464)*(j:ℤ)^4 + (710664192)*(j:ℤ)^5 + (712212480)*(j:ℤ)^6 + (382205952)*(j:ℤ)^7 + (84934656)*(j:ℤ)^8
def zzy (j : ℕ) : ℤ := (-36981) + (-697544)*(j:ℤ)^1 + (-5044032)*(j:ℤ)^2 + (-18611040)*(j:ℤ)^3 + (-38465280)*(j:ℤ)^4 + (-45029376)*(j:ℤ)^5 + (-27869184)*(j:ℤ)^6 + (-7077888)*(j:ℤ)^7

theorem zz_base (j : ℕ) :
    P (8 * (j + 1)) = P (8 * j) * ⟨16 * zzx j, 16 * (4 * zzy j)⟩ := by
  have e : 8 * (j + 1) = 8 * j + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
  rw [e]
  simp only [zz_P_succ, mul_assoc]
  congr 1
  apply Zsqrtd.ext
  · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, factor, zzx]; push_cast; ring
  · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, factor, zzy]; push_cast; ring

theorem zz_lipx (i j : ℕ) : 4 * ((i : ℤ) - j) ∣ zzx i - zzx j := by
  obtain ⟨w1, h1⟩ := sub_dvd_pow_sub_pow (i:ℤ) (j:ℤ) 1
  obtain ⟨w2, h2⟩ := sub_dvd_pow_sub_pow (i:ℤ) (j:ℤ) 2
  obtain ⟨w3, h3⟩ := sub_dvd_pow_sub_pow (i:ℤ) (j:ℤ) 3
  obtain ⟨w4, h4⟩ := sub_dvd_pow_sub_pow (i:ℤ) (j:ℤ) 4
  obtain ⟨w5, h5⟩ := sub_dvd_pow_sub_pow (i:ℤ) (j:ℤ) 5
  obtain ⟨w6, h6⟩ := sub_dvd_pow_sub_pow (i:ℤ) (j:ℤ) 6
  obtain ⟨w7, h7⟩ := sub_dvd_pow_sub_pow (i:ℤ) (j:ℤ) 7
  obtain ⟨w8, h8⟩ := sub_dvd_pow_sub_pow (i:ℤ) (j:ℤ) 8
  refine ⟨(453708)*w1 + (6004932)*w2 + (33892992)*w3 + (102263616)*w4 + (177666048)*w5 + (178053120)*w6 + (95551488)*w7 + (21233664)*w8, ?_⟩
  simp only [zzx]
  linear_combination (1814832)*h1 + (24019728)*h2 + (135571968)*h3 + (409054464)*h4 + (710664192)*h5 + (712212480)*h6 + (382205952)*h7 + (84934656)*h8

theorem zz_lipy (i j : ℕ) : 4 * ((i : ℤ) - j) ∣ zzy i - zzy j := by
  obtain ⟨w1, h1⟩ := sub_dvd_pow_sub_pow (i:ℤ) (j:ℤ) 1
  obtain ⟨w2, h2⟩ := sub_dvd_pow_sub_pow (i:ℤ) (j:ℤ) 2
  obtain ⟨w3, h3⟩ := sub_dvd_pow_sub_pow (i:ℤ) (j:ℤ) 3
  obtain ⟨w4, h4⟩ := sub_dvd_pow_sub_pow (i:ℤ) (j:ℤ) 4
  obtain ⟨w5, h5⟩ := sub_dvd_pow_sub_pow (i:ℤ) (j:ℤ) 5
  obtain ⟨w6, h6⟩ := sub_dvd_pow_sub_pow (i:ℤ) (j:ℤ) 6
  obtain ⟨w7, h7⟩ := sub_dvd_pow_sub_pow (i:ℤ) (j:ℤ) 7
  obtain ⟨w8, h8⟩ := sub_dvd_pow_sub_pow (i:ℤ) (j:ℤ) 8
  refine ⟨(-174386)*w1 + (-1261008)*w2 + (-4652760)*w3 + (-9616320)*w4 + (-11257344)*w5 + (-6967296)*w6 + (-1769472)*w7, ?_⟩
  simp only [zzy]
  linear_combination (-697544)*h1 + (-5044032)*h2 + (-18611040)*h3 + (-38465280)*h4 + (-45029376)*h5 + (-27869184)*h6 + (-7077888)*h7

theorem zz_oddx (j : ℕ) : Odd (zzx j) := by
  obtain ⟨w, hw⟩ := zz_lipx j 0
  have h0 : zzx 0 = 17311 := by simp [zzx]
  rw [mul_assoc] at hw
  generalize ((j : ℤ) - (0 : ℕ)) * w = t at hw
  exact ⟨2 * t + 8655, by omega⟩

theorem zz_oddy (j : ℕ) : Odd (zzy j) := by
  obtain ⟨w, hw⟩ := zz_lipy j 0
  have h0 : zzy 0 = -36981 := by simp [zzy]
  rw [mul_assoc] at hw
  generalize ((j : ℤ) - (0 : ℕ)) * w = t at hw
  exact ⟨2 * t - 18491, by omega⟩

theorem zz_lev (m : ℕ) : ∃ x y : ℕ → ℤ, (∀ j, Odd (x j)) ∧ (∀ j, Odd (y j)) ∧
    (∀ i j : ℕ, 4 * ((i : ℤ) - j) ∣ x i - x j) ∧ (∀ i j : ℕ, 4 * ((i : ℤ) - j) ∣ y i - y j) ∧
    ∀ j : ℕ, P (8 * 2 ^ m * (j + 1)) = P (8 * 2 ^ m * j) *
      ⟨2 ^ (4 * 2 ^ m) * x j, 2 ^ (4 * 2 ^ m) * (2 ^ (m + 2) * y j)⟩ := by
  induction m with
  | zero =>
    refine ⟨zzx, zzy, zz_oddx, zz_oddy, zz_lipx, zz_lipy, fun j => ?_⟩
    have h := zz_base j
    norm_num at h ⊢
    exact h
  | succ m ih =>
    obtain ⟨x, y, ox, oy, lx, ly, h⟩ := ih
    have hu : ∀ j : ℕ, ∃ u, x (2 * j + 1) = x (2 * j) + 4 * u := fun j => by
      obtain ⟨u, hu⟩ := lx (2 * j + 1) (2 * j)
      exact ⟨u, by push_cast at hu; linear_combination hu⟩
    have hv : ∀ j : ℕ, ∃ u, y (2 * j + 1) = y (2 * j) + 4 * u := fun j => by
      obtain ⟨u, hu⟩ := ly (2 * j + 1) (2 * j)
      exact ⟨u, by push_cast at hu; linear_combination hu⟩
    choose u hu using hu
    choose v hv using hv
    refine ⟨fun j => x (2 * j) * x (2 * j + 1) - 3 * (2 ^ (m + 2) * 2 ^ (m + 2)) *
        (y (2 * j) * y (2 * j + 1)),
      fun j => x (2 * j) * y (2 * j) + 2 * (x (2 * j) * v j + u j * y (2 * j)), ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      have h1 := (ox (2 * j)).mul (ox (2 * j + 1))
      refine h1.sub_even ?_
      refine ⟨3 * (2 ^ (m + 1) * 2 ^ (m + 2)) * (y (2 * j) * y (2 * j + 1)), by ring⟩
    · intro j
      exact ((ox (2 * j)).mul (oy (2 * j))).add_even (even_two_mul _)
    · intro i j
      obtain ⟨a, ha⟩ := lx (2 * i) (2 * j)
      obtain ⟨a', ha'⟩ := lx (2 * i + 1) (2 * j + 1)
      obtain ⟨c, hc⟩ := ly (2 * i) (2 * j)
      obtain ⟨c', hc'⟩ := ly (2 * i + 1) (2 * j + 1)
      push_cast at ha ha' hc hc'
      refine ⟨2 * (a * x (2 * i + 1) + x (2 * j) * a') - 3 * (2 ^ (m + 2) * 2 ^ (m + 2)) *
        (2 * (c * y (2 * i + 1) + y (2 * j) * c')), ?_⟩
      linear_combination x (2 * i + 1) * ha + x (2 * j) * ha' -
        3 * (2 ^ (m + 2) * 2 ^ (m + 2)) * (y (2 * i + 1) * hc + y (2 * j) * hc')
    · intro i j
      obtain ⟨a, ha⟩ := lx (2 * i) (2 * j)
      obtain ⟨a', ha'⟩ := lx (2 * i + 1) (2 * j + 1)
      obtain ⟨c, hc⟩ := ly (2 * i) (2 * j)
      obtain ⟨c', hc'⟩ := ly (2 * i + 1) (2 * j + 1)
      push_cast at ha ha' hc hc'
      refine ⟨a * y (2 * i + 1) + x (2 * j) * c' + a' * y (2 * i) + x (2 * j + 1) * c, ?_⟩
      have h2 : (2 : ℤ) ≠ 0 := by norm_num
      apply mul_left_cancel₀ h2
      have ei : 2 * (x (2 * i) * y (2 * i) + 2 * (x (2 * i) * v i + u i * y (2 * i))) =
          x (2 * i) * y (2 * i + 1) + x (2 * i + 1) * y (2 * i) := by rw [hu, hv]; ring
      have ej : 2 * (x (2 * j) * y (2 * j) + 2 * (x (2 * j) * v j + u j * y (2 * j))) =
          x (2 * j) * y (2 * j + 1) + x (2 * j + 1) * y (2 * j) := by rw [hu, hv]; ring
      linear_combination ei - ej + y (2 * i + 1) * ha + x (2 * j) * hc' + y (2 * i) * ha' +
        x (2 * j + 1) * hc
    · intro j
      have e1 : 8 * 2 ^ (m + 1) * (j + 1) = 8 * 2 ^ m * (2 * j + 1 + 1) := by ring
      have e2 : 8 * 2 ^ (m + 1) * j = 8 * 2 ^ m * (2 * j) := by ring
      have e3 : (2 : ℤ) ^ (4 * 2 ^ (m + 1)) = 2 ^ (4 * 2 ^ m) * 2 ^ (4 * 2 ^ m) := by
        rw [← pow_add]; congr 1; ring
      have e4 : (2 : ℤ) ^ (m + 1 + 2) = 2 * 2 ^ (m + 2) := by ring
      rw [e1, e2, h, h, mul_assoc, e3, e4]
      generalize (2 : ℤ) ^ (4 * 2 ^ m) = A
      generalize (2 : ℤ) ^ (m + 2) = E
      congr 1
      apply Zsqrtd.ext
      · simp only [Zsqrtd.re_mul]; ring
      · simp only [Zsqrtd.im_mul, hu, hv]; ring

theorem zz_run (m r : ℕ) : ∃ X Y : ℤ, Odd X ∧ (2 : ℤ) ∣ Y - r ∧
    P (8 * 2 ^ m * r) = ⟨2 ^ (4 * (2 ^ m * r)) * X, 2 ^ (4 * (2 ^ m * r)) * (2 ^ (m + 2) * Y)⟩ := by
  obtain ⟨x, y, ox, oy, -, -, h⟩ := zz_lev m
  induction r with
  | zero =>
    refine ⟨1, 0, odd_one, by simp, ?_⟩
    rw [Nat.mul_zero, zz_P_zero]
    apply Zsqrtd.ext <;> simp
  | succ r ih =>
    obtain ⟨X, Y, hX, ⟨t, ht⟩, hP⟩ := ih
    obtain ⟨a, ha⟩ := hX
    obtain ⟨c, hc⟩ := ox r
    obtain ⟨d, hd⟩ := oy r
    refine ⟨X * x r - 3 * (2 ^ (m + 2) * 2 ^ (m + 2)) * (Y * y r), X * y r + Y * x r, ?_, ?_, ?_⟩
    · refine (Odd.mul ⟨a, ha⟩ ⟨c, hc⟩).sub_even ?_
      exact ⟨3 * (2 ^ (m + 1) * 2 ^ (m + 2)) * (Y * y r), by ring⟩
    · refine ⟨2 * a * d + a + d + Y * c + t, ?_⟩
      rw [hc, hd, ha]; push_cast; linear_combination ht
    · have e : (2 : ℤ) ^ (4 * (2 ^ m * (r + 1))) = 2 ^ (4 * (2 ^ m * r)) * 2 ^ (4 * 2 ^ m) := by
        rw [← pow_add]; congr 1; ring
      rw [h, hP, e]
      apply Zsqrtd.ext
      · simp only [Zsqrtd.re_mul]; ring
      · simp only [Zsqrtd.im_mul]; ring

theorem zz_eight (q : ℕ) (hq : 1 ≤ q) : ∃ (m r : ℕ) (X Y : ℤ), Odd X ∧ Odd Y ∧ q = 2 ^ m * r ∧
    1 ≤ r ∧ P (8 * q) = ⟨2 ^ (4 * q) * X, 2 ^ (4 * q) * (2 ^ (m + 2) * Y)⟩ := by
  obtain ⟨m, r, ⟨s, hs⟩, hr⟩ := Nat.exists_eq_two_pow_mul_odd (n := q) (by omega)
  obtain ⟨X, Y, hX, ⟨t, ht⟩, hP⟩ := zz_run m r
  refine ⟨m, r, X, Y, hX, ⟨t + s, ?_⟩, hr, by omega, ?_⟩
  · rw [hs] at ht; push_cast at ht; linarith
  · rw [mul_assoc, ← hr] at hP; exact hP

theorem zz_eight' (q : ℕ) : ∃ a c : ℤ,
    P (8 * q + 0) = ⟨2 ^ (4 * q) * (2 * a + 1), 2 ^ (4 * q) * (4 * c)⟩ := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine ⟨0, 0, ?_⟩
    rw [Nat.mul_zero, Nat.add_zero, zz_P_zero]
    apply Zsqrtd.ext <;> simp
  · obtain ⟨m, r, X, Y, ⟨a, ha⟩, -, -, -, h⟩ := zz_eight q hq
    refine ⟨a, 2 ^ m * Y, ?_⟩
    rw [Nat.add_zero, h, ha]
    apply Zsqrtd.ext
    · rfl
    · simp only; ring

theorem zz_st (q k : ℕ) (Z u v : ℤ) (h : P (8 * q + k) = ⟨Z * u, Z * v⟩) :
    ∃ u' v' α β : ℤ, P (8 * q + (k + 1)) = ⟨Z * u', Z * v'⟩ ∧
      u' = u + 8 * α - 3 * (((k : ℤ) + 1) * v) ∧ v' = v + 8 * β + ((k : ℤ) + 1) * u := by
  refine ⟨_, _, -3 * q * v, q * u, ?_, rfl, rfl⟩
  apply Zsqrtd.ext
  · rw [← Nat.add_assoc, zz_re_succ, h]; push_cast; ring
  · rw [← Nat.add_assoc, zz_im_succ, h]; push_cast; ring

theorem zz_small (q r : ℕ) (h1 : 1 ≤ r) (h6 : r ≤ 6) : ∃ (e : ℕ) (w : ℤ),
    8 * q + r ≤ 2 * e + 2 ∧ 2 * e ≤ 8 * q + r + 8 ∧ b (8 * q + r) = 2 ^ e * (2 * w + 1) := by
  obtain ⟨a, c, h0⟩ := zz_eight' q
  obtain ⟨u1, v1, α1, β1, p1, hu1, hv1⟩ := zz_st q 0 _ _ _ h0
  obtain ⟨u2, v2, α2, β2, p2, hu2, hv2⟩ := zz_st q _ _ _ _ p1
  obtain ⟨u3, v3, α3, β3, p3, hu3, hv3⟩ := zz_st q _ _ _ _ p2
  obtain ⟨u4, v4, α4, β4, p4, hu4, hv4⟩ := zz_st q _ _ _ _ p3
  obtain ⟨u5, v5, α5, β5, p5, hu5, hv5⟩ := zz_st q _ _ _ _ p4
  obtain ⟨u6, v6, α6, β6, p6, hu6, hv6⟩ := zz_st q _ _ _ _ p5
  norm_num at hu1 hv1 hu2 hv2 hu3 hv3 hu4 hv4 hu5 hv5 hu6 hv6
  have lo : ∀ v : ℤ, v % 2 = 1 → (2 : ℤ) ^ (4 * q) * v = 2 ^ (4 * q) * (2 * (v / 2) + 1) := by
    intro v hv; congr 1; omega
  have hi : ∀ v : ℤ, v % 8 = 4 → (2 : ℤ) ^ (4 * q) * v = 2 ^ (4 * q + 2) * (2 * (v / 8) + 1) := by
    intro v hv
    have : v = 4 * (2 * (v / 8) + 1) := by omega
    rw [pow_add]; linear_combination (2 : ℤ) ^ (4 * q) * this
  unfold b
  have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨4 * q, v1 / 2, by omega, by omega, by rw [p1]; exact lo _ (by omega)⟩
  · exact ⟨4 * q, v2 / 2, by omega, by omega, by rw [p2]; exact lo _ (by omega)⟩
  · exact ⟨4 * q + 2, v3 / 8, by omega, by omega, by rw [p3]; exact hi _ (by omega)⟩
  · exact ⟨4 * q + 2, v4 / 8, by omega, by omega, by rw [p4]; exact hi _ (by omega)⟩
  · exact ⟨4 * q + 2, v5 / 8, by omega, by omega, by rw [p5]; exact hi _ (by omega)⟩
  · exact ⟨4 * q + 2, v6 / 8, by omega, by omega, by rw [p6]; exact hi _ (by omega)⟩

theorem zz_two (n : ℕ) (hn : 1 ≤ n) : ∃ (e m : ℕ) (w : ℤ),
    n ≤ 2 * e + 2 ∧ 2 * e ≤ n + 2 * m + 8 ∧ 2 ^ m ≤ n ∧ b n = 2 ^ e * (2 * w + 1) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 8 ∧ n = 8 * q + r :=
    ⟨n / 8, n % 8, Nat.mod_lt _ (by norm_num), by omega⟩
  by_cases h0 : r = 0
  · subst h0
    obtain ⟨m, s, X, Y, -, ⟨w, hw⟩, hq, hs, h⟩ := zz_eight q (by omega)
    have hm : 2 ^ m ≤ q := by rw [hq]; exact Nat.le_mul_of_pos_right _ hs
    refine ⟨4 * q + (m + 2), m, w, by omega, by omega, by omega, ?_⟩
    unfold b
    rw [Nat.add_zero, h, hw, pow_add]
    simp only
    ring
  by_cases h7 : r = 7
  · subst h7
    obtain ⟨m, s, X, Y, -, ⟨y, hy⟩, hq, hs, h⟩ := zz_eight (q + 1) (by omega)
    have hm : 2 ^ m ≤ q + 1 := by
      calc 2 ^ m ≤ 2 ^ m * s := Nat.le_mul_of_pos_right _ hs
        _ = q + 1 := hq.symm
    have hR := zz_re_succ (8 * q + 7)
    have hI := zz_im_succ (8 * q + 7)
    have e8 : 8 * q + 7 + 1 = 8 * (q + 1) := by ring
    have hN : ((8 * q + 7 : ℕ) : ℤ) + 1 = 8 * (2 ^ m * s) := by
      have : ((q + 1 : ℕ) : ℤ) = 2 ^ m * s := by rw [hq]; push_cast; ring
      push_cast at this ⊢; linarith
    rw [e8, h, hN] at hR hI
    simp only at hR hI
    have key : (P (8 * q + 7)).im * (1 + 3 * (8 * (2 ^ m * (s : ℤ))) ^ 2) =
        2 ^ (4 * (q + 1) + (m + 2)) * (Y - 2 * s * X) := by
      rw [pow_add]
      linear_combination (-1 : ℤ) * hI + 8 * (2 ^ m * (s : ℤ)) * hR
    have cop : IsCoprime ((2 : ℤ) ^ (4 * (q + 1) + (m + 2)))
        (1 + 3 * (8 * (2 ^ m * (s : ℤ))) ^ 2) := by
      apply IsCoprime.pow_left
      exact ⟨-(96 * (2 ^ m * (s : ℤ)) ^ 2), 1, by ring⟩
    obtain ⟨t, ht⟩ := cop.dvd_of_dvd_mul_right (Dvd.intro _ key.symm)
    have h2 : (2 : ℤ) ^ (4 * (q + 1) + (m + 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [ht, mul_assoc] at key
    have k2 := mul_left_cancel₀ h2 key
    refine ⟨4 * (q + 1) + (m + 2), m, y - s * X - 96 * (2 ^ m * (s : ℤ)) ^ 2 * t,
      by omega, by omega, by omega, ?_⟩
    unfold b
    rw [ht]
    congr 1
    linear_combination k2 + hy
  · obtain ⟨e, w, h1, h2, h3⟩ := zz_small q r (by omega) (by omega)
    exact ⟨e, 0, w, h1, by omega, by simp; omega, h3⟩

theorem zz_b_ne (n : ℕ) (hn : 1 ≤ n) : b n ≠ 0 := by
  obtain ⟨e, m, w, -, -, -, h⟩ := zz_two n hn
  rw [h]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by omega)

theorem zz_val (n : ℕ) (hn : 1 ≤ n) : ∃ m : ℕ, n ≤ 2 * padicValInt 2 (b n) + 2 ∧
    2 * padicValInt 2 (b n) ≤ n + 2 * m + 8 ∧ 2 ^ m ≤ n := by
  obtain ⟨e, m, w, h1, h2, h3, h⟩ := zz_two n hn
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv : padicValInt 2 (b n) = e := by
    have h0 := zz_b_ne n hn
    apply le_antisymm
    · by_contra hc
      have := ((padicValInt_dvd_iff (p := 2) (e + 1) (b n)).2 (Or.inr (by omega)))
      rw [h, pow_succ] at this
      push_cast at this
      have := (mul_dvd_mul_iff_left (pow_ne_zero e (by norm_num : (2 : ℤ) ≠ 0))).1 this
      omega
    · have := ((padicValInt_dvd_iff (p := 2) e (b n)).1 (by rw [h]; push_cast; exact Dvd.intro _ rfl))
      exact this.resolve_left h0
  exact ⟨m, by omega, by omega, h3⟩

theorem zz_lim : Filter.Tendsto (fun n : ℕ => (padicValInt 2 (b n) : ℝ) / (n : ℝ)) Filter.atTop
    (nhds (1 / 2)) := by
  have hl : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hc : Filter.Tendsto (fun n : ℕ => (4 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 4
  have hs := (hl.const_mul (1 / Real.log 2)).add hc
  rw [mul_zero, add_zero] at hs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => norm_nonneg _) ?_ hs
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  obtain ⟨m, h1, h2, h3⟩ := zz_val n hn
  generalize padicValInt 2 (b n) = e at h1 h2 ⊢
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : (m : ℝ) ≤ 1 / Real.log 2 * Real.log n := by
    have h3' : ((2 : ℝ) ^ m) ≤ n := by exact_mod_cast h3
    have := Real.log_le_log (by positivity) h3'
    rw [Real.log_pow] at this
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ l2]
    exact this
  have h1' : (n : ℝ) ≤ 2 * e + 2 := by exact_mod_cast h1
  have h2' : (2 : ℝ) * e ≤ n + 2 * m + 8 := by exact_mod_cast h2
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have e1 : (e : ℝ) / n - 1 / 2 = (e - n / 2) / n := by field_simp
  have e2 : 1 / Real.log 2 * (Real.log n / n) + 4 / n = (1 / Real.log 2 * Real.log n + 4) / n := by
    ring
  rw [e1, e2, Real.norm_eq_abs, abs_div, abs_of_pos hn0]
  apply div_le_div_of_nonneg_right _ hn0.le
  rw [abs_le]
  constructor <;> linarith

/- general primes -/
theorem zz_norm_dvd {p : ℕ} (hp : p.Prime) (H : ∀ k : ℕ, ¬ (p : ℤ) ∣ 1 + 3 * (k : ℤ) ^ 2) (n : ℕ) :
    ¬ (p : ℤ) ∣ (P n).norm := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  induction n with
  | zero => rw [zz_P_zero, Zsqrtd.norm_one]; exact hp'.not_dvd_one
  | succ n ih =>
    rw [zz_P_succ, Zsqrtd.norm_mul]
    intro h
    rcases hp'.dvd_or_dvd h with h | h
    · exact ih h
    · apply H (n + 1)
      have e : (factor (n + 1)).norm = 1 + 3 * ((n + 1 : ℕ) : ℤ) ^ 2 := by
        rw [Zsqrtd.norm_def]; simp only [factor]; ring
      rw [← e]; exact h

theorem zz_not_dvd {p : ℕ} (hp : p.Prime) (H : ∀ k : ℕ, ¬ (p : ℤ) ∣ 1 + 3 * (k : ℤ) ^ 2) (t : ℕ) :
    ∃ n ≥ t, ¬ (p : ℤ) ∣ b n := by
  by_contra hc
  push Not at hc
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have h1 := hc (p * t) (Nat.le_mul_of_pos_left _ hp.pos)
  have h2 := hc (p * t + 1) (le_trans (Nat.le_mul_of_pos_left _ hp.pos) (Nat.le_succ _))
  unfold b at h1 h2
  rw [zz_im_succ] at h2
  have h3 := (dvd_add_right h1).1 h2
  have h4 : (p : ℤ) ∣ (P (p * t)).re := by
    have : (((p * t : ℕ) : ℤ) + 1) * (P (p * t)).re = p * (t * (P (p * t)).re) + (P (p * t)).re := by
      push_cast; ring
    rw [this] at h3
    exact (dvd_add_right (Dvd.intro _ rfl)).1 h3
  apply zz_norm_dvd hp H (p * t)
  rw [Zsqrtd.norm_def]
  exact dvd_sub (h4.mul_right _) (h1.mul_left _)

theorem zz_star (n k : ℕ) : ((n : ℤ) : Zsqrtd (-3)) ∣
    (∏ i ∈ Finset.range k, star (factor (n - i))) - ∏ i ∈ Finset.range k, factor i ∨ n < k := by
  induction k with
  | zero => left; simp
  | succ k ih =>
    by_cases hk : n < k + 1
    · right; exact hk
    left
    have ih := ih.resolve_right (by omega)
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have h : ((n : ℤ) : Zsqrtd (-3)) ∣ star (factor (n - k)) - factor k := by
      rw [Zsqrtd.intCast_dvd]
      constructor
      · simp [factor]
      · refine ⟨-1, ?_⟩
        simp only [factor, Zsqrtd.im_sub, Zsqrtd.im_star]
        rw [Nat.cast_sub (by omega)]; ring
    have := dvd_add (h.mul_left (∏ i ∈ Finset.range k, star (factor (n - i))))
      (ih.mul_right (factor k))
    convert this using 1
    ring

theorem zz_dvd_two_b (n : ℕ) : (n : ℤ) ∣ 2 * b n := by
  have h := (zz_star n n).resolve_right (lt_irrefl _)
  have h1 : ∏ i ∈ Finset.range n, star (factor (n - i)) = star (P n) := by
    unfold P
    rw [← Finset.prod_range_reflect, star_prod]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    congr 2; omega
  have h2 : P n = (∏ i ∈ Finset.range n, factor i) * factor n := by
    have e0 : factor 0 = 1 := by apply Zsqrtd.ext <;> simp [factor]
    rw [← Finset.prod_range_succ, Finset.prod_range_succ', e0, mul_one]; rfl
  have h3 : ((n : ℤ) : Zsqrtd (-3)) ∣ P n - ∏ i ∈ Finset.range n, factor i := by
    rw [h2]
    have : ((n : ℤ) : Zsqrtd (-3)) ∣ factor n - 1 := by
      rw [Zsqrtd.intCast_dvd]; constructor <;> simp [factor]
    convert this.mul_left (∏ i ∈ Finset.range n, factor i) using 1
    ring
  rw [h1] at h
  have h4 := dvd_sub h3 h
  rw [Zsqrtd.intCast_dvd] at h4
  have h5 := h4.2
  simp only [Zsqrtd.im_sub, Zsqrtd.im_star] at h5
  convert h5 using 1
  unfold b; ring

theorem zz_high {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (t k : ℕ) :
    ∃ n ≥ t, b n ≠ 0 ∧ (p : ℤ) ^ k ∣ b n := by
  have hpos : 1 ≤ p ^ (k + t) := Nat.one_le_pow _ _ hp.pos
  refine ⟨p ^ (k + t), ?_, zz_b_ne _ hpos, ?_⟩
  · have := Nat.lt_pow_self (n := k + t) hp.one_lt
    omega
  · have h := zz_dvd_two_b (p ^ (k + t))
    have cop : IsCoprime ((p : ℤ) ^ k) 2 := by
      apply IsCoprime.pow_left
      have := (Nat.coprime_primes hp Nat.prime_two).2 h2
      exact_mod_cast Nat.isCoprime_iff_coprime.2 this
    apply cop.dvd_of_dvd_mul_left
    refine dvd_trans ?_ h
    push_cast
    exact pow_dvd_pow _ (Nat.le_add_right _ _)

theorem zz_inert {p : ℕ} (hp : p.Prime) (h : p = 3 ∨ p % 6 = 5) (k : ℕ) :
    ¬ (p : ℤ) ∣ 1 + 3 * (k : ℤ) ^ 2 := by
  intro hd
  rcases h with rfl | h
  · rw [Nat.cast_ofNat] at hd
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hz : (1 : ZMod p) + 3 * (k : ZMod p) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
    push_cast at this; exact this
  have hn : ∀ a : ℕ, 0 < a → a < p → ((a : ℕ) : ZMod p) ≠ 0 := by
    intro a ha hap h0
    have := Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff a p).1 h0)
    omega
  have n2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast hn 2 (by omega) (by omega)
  have n3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast hn 3 (by omega) (by omega)
  obtain ⟨z, hz1⟩ : ∃ z : ZMod p, 2 * z = 3 * k - 1 := ⟨2⁻¹ * (3 * k - 1), by
    rw [← mul_assoc, mul_inv_cancel₀ n2, one_mul]⟩
  have n4 : (4 : ZMod p) ≠ 0 := by
    have := mul_ne_zero n2 n2
    norm_num at this ⊢; exact this
  have q : z ^ 2 + z + 1 = 0 := by
    apply mul_left_cancel₀ n4
    linear_combination (2 * z + 3 * k - 1 + 2) * hz1 + 3 * hz
  have c3 : z ^ 3 = 1 := by linear_combination (z - 1) * q
  have z0 : z ≠ 0 := by rintro rfl; norm_num at q
  have f := ZMod.pow_card_sub_one_eq_one z0
  obtain ⟨a, ha⟩ : ∃ a, p - 1 = 3 * a + 1 := ⟨(p - 2) / 3, by omega⟩
  rw [ha, pow_succ, pow_mul, c3, one_pow, one_mul] at f
  rw [f] at q
  apply n3
  linear_combination q

theorem zz_split {p : ℕ} (hp : p.Prime) (h : p % 6 = 1) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p : ℤ) ∣ 1 + 3 * (k : ℤ) ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card (G := (ZMod p)ˣ) 3
    (by rw [ZMod.card_units]; omega)
  have g3 : ((g : ZMod p)) ^ 3 = 1 := by
    have := pow_orderOf_eq_one g
    rw [hg] at this
    rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
  have g1 : (g : ZMod p) - 1 ≠ 0 := by
    intro h0
    have : g = 1 := Units.ext (sub_eq_zero.1 h0)
    rw [this, orderOf_one] at hg
    omega
  have q : (g : ZMod p) ^ 2 + g + 1 = 0 := by
    apply mul_left_cancel₀ g1
    linear_combination g3
  have n3 : (3 : ZMod p) ≠ 0 := by
    intro h0
    have h0' : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 p).1 h0')
    have := hp.two_le
    omega
  obtain ⟨x, hx⟩ : ∃ x : ZMod p, 3 * x = 2 * g + 1 := ⟨3⁻¹ * (2 * g + 1), by
    rw [← mul_assoc, mul_inv_cancel₀ n3, one_mul]⟩
  have hx2 : 1 + 3 * x ^ 2 = 0 := by
    apply mul_left_cancel₀ n3
    linear_combination (3 * x + 2 * g + 1) * hx + 4 * q
  refine ⟨x.val, ?_, ZMod.val_lt x, ?_⟩
  · rw [Nat.pos_iff_ne_zero]
    intro h0
    rw [(ZMod.val_eq_zero x).1 h0] at hx2
    norm_num at hx2
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact hx2

theorem zz_split_pow {p : ℕ} (hp : p.Prime) (h : p % 6 = 1) (q : ℕ) :
    (((p : ℤ) ^ q : ℤ) : Zsqrtd (-3)) ∣ P (p * q) := by
  obtain ⟨k, k0, kp, c, hc⟩ := zz_split hp h
  induction q with
  | zero => simp
  | succ q ih =>
    have e : P (p * (q + 1)) = P (p * q) * ∏ i ∈ Finset.range p, factor (p * q + i + 1) := by
      unfold P; rw [mul_add, mul_one, Finset.prod_range_add]
    rw [e, pow_succ, Int.cast_mul]
    apply mul_dvd_mul ih
    have hs : ({k - 1, p - k - 1} : Finset ℕ) ⊆ Finset.range p := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_range]; omega
    refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ _ hs)
    rw [Finset.prod_pair (by omega)]
    have e1 : p * q + (k - 1) + 1 = p * q + k := by omega
    have e2 : p * q + (p - k - 1) + 1 = p * q + (p - k) := by omega
    rw [e1, e2, Zsqrtd.intCast_dvd]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, factor]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub kp.le, Nat.cast_mul]
    constructor
    · refine ⟨c - 3 * (p * q * q + q * p + k), ?_⟩
      linear_combination hc
    · exact ⟨2 * q + 1, by ring⟩

theorem zz_event {p : ℕ} (hp : p.Prime) (h : p ≠ 3 ∧ p % 6 ≠ 5) (k : ℕ) :
    ∃ t : ℕ, ∀ n ≥ t, (p : ℤ) ^ k ∣ b n := by
  by_cases h2 : p = 2
  · subst h2
    refine ⟨2 * k + 2, fun n hn => ?_⟩
    obtain ⟨e, m, w, h1, -, -, hb⟩ := zz_two n (by omega)
    rw [hb]
    exact (pow_dvd_pow _ (by omega : k ≤ e)).mul_right _
  · have h1 : p % 6 = 1 := by
      have a2 : ¬ 2 ∣ p := fun hd => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd).symm
      have a3 : ¬ 3 ∣ p := fun hd => h.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 hd).symm
      have := h.2
      omega
    refine ⟨p * k, fun n hn => ?_⟩
    have hd : P (p * k) ∣ P n :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono hn)
    exact ((Zsqrtd.intCast_dvd _ _).1 ((zz_split_pow hp h1 k).trans hd)).2

theorem zz_osc {p : ℕ} (hp : p.Prime) (h : p = 3 ∨ p % 6 = 5) : Oscillates p :=
  ⟨zz_not_dvd hp (zz_inert hp h), zz_high hp (by omega)⟩

end OeisA363412Corrected

open OMA.S_oeis_a363412 OeisA363412Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a363412.main := by
  intro p hp
  refine ⟨?_, ⟨fun ho => ?_, zz_osc hp⟩, zz_event hp, fun _ => zz_lim⟩
  · by_cases h : p = 3 ∨ p % 6 = 5
    · obtain ⟨n, -, h1, h2⟩ := (zz_osc hp h).2 0 1
      exact ⟨n, h1, by rwa [pow_one] at h2⟩
    · obtain ⟨t, ht⟩ := zz_event hp (not_or.1 h) 1
      have := ht (t + 1) (Nat.le_succ t)
      exact ⟨t + 1, zz_b_ne _ (Nat.le_add_left 1 t), by rwa [pow_one] at this⟩
  · by_contra h
    obtain ⟨t, ht⟩ := zz_event hp (not_or.1 h) 1
    obtain ⟨n, hn, hnd⟩ := ho.1 t
    have := ht n hn
    rw [pow_one] at this
    exact hnd this
