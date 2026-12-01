import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic

/-!
# Symmetric Unimodal Sequences and Correlation Monotonicity

We formalize nonnegative/positive, midpoint-symmetric, unimodal finite sequences
and prove via symmetric interval indicator decomposition that:
1. Same-length autocorrelation `(f ⋆ f)(s)` is maximized at `s = 0` and, among
   all nonzero shifts `s ≠ 0`, is maximized at `|s| = 1`.
2. Shifted-length cross-correlation `(c ⋆ d)(s)` between a length-`ℓ` sequence
   and a length-`(ℓ + 1)` sequence satisfies `(c ⋆ d)(0) = (c ⋆ d)(1)` and is
   maximized over all `s : ℤ` at `s = 0` (and `s = 1`).
-/

namespace SpectralGapDiscovery

open Finset BigOperators

/-- A nonnegative, midpoint-symmetric, unimodal sequence on `Fin n`. -/
structure SymmUnimodal (n : ℕ) (f : Fin n → ℝ) : Prop where
  nonneg : ∀ i : Fin n, 0 ≤ f i
  symm : ∀ i : Fin n, f ⟨n - 1 - i.1, by omega⟩ = f i
  mono : ∀ i j : Fin n, i.1 ≤ j.1 → 2 * j.1 ≤ n - 1 → f i ≤ f j

/-- A strictly positive, midpoint-symmetric, unimodal sequence on `Fin n`. -/
structure PosSymmUnimodal (n : ℕ) (f : Fin n → ℝ) : Prop extends SymmUnimodal n f where
  pos : ∀ i : Fin n, 0 < f i

/-- Centered indicator of the symmetric interval `[k, n - 1 - k]` inside `Fin n`. -/
def symmInd (n k : ℕ) (i : Fin n) : ℝ :=
  if k ≤ i.1 ∧ i.1 ≤ n - 1 - k then 1 else 0

/-- Cross-correlation of `f : Fin m → ℝ` and `g : Fin n → ℝ` at integer shift `s : ℤ`:
`∑_{i} f(i) g(i + s)` summed over `0 ≤ i < m` with `0 ≤ i + s < n`. -/
def corr (m n : ℕ) (f : Fin m → ℝ) (g : Fin n → ℝ) (s : ℤ) : ℝ :=
  ∑ i : Fin m, if h : 0 ≤ (i.1 : ℤ) + s ∧ (i.1 : ℤ) + s < (n : ℤ) then
    f i * g ⟨((i.1 : ℤ) + s).toNat, by omega⟩
  else 0

/-- Telescoping coefficients for the symmetric indicator decomposition. -/
def decompCoeff {n : ℕ} (f : Fin n → ℝ) (k : ℕ) : ℝ :=
  if hk : k < n then
    if k = 0 then f ⟨0, by omega⟩ else f ⟨k, hk⟩ - f ⟨k - 1, by omega⟩
  else 0

lemma decompCoeff_nonneg {n : ℕ} {f : Fin n → ℝ} (hf : SymmUnimodal n f)
    {k : ℕ} (hk : k < (n + 1) / 2) : 0 ≤ decompCoeff f k := by
  unfold decompCoeff
  have hkn : k < n := by omega
  rw [dite_eq_left_of_eq_true (eq_true hkn)]
  split_ifs with h0
  · exact hf.nonneg ⟨0, by omega⟩
  · have hle : f ⟨k - 1, by omega⟩ ≤ f ⟨k, hkn⟩ :=
      hf.mono ⟨k - 1, by omega⟩ ⟨k, hkn⟩ (by dsimp; omega) (by dsimp; omega)
    linarith

/-- Helper: telescoping sum of `decompCoeff f` up to `m < n` equals `f m`. -/
lemma sum_decompCoeff_range {n : ℕ} (f : Fin n → ℝ) (m : ℕ) (hm : m < n) :
    ∑ k ∈ range (m + 1), decompCoeff f k = f ⟨m, hm⟩ := by
  induction m with
  | zero =>
    simp [decompCoeff, hm]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    unfold decompCoeff
    rw [dite_eq_left_of_eq_true (eq_true hm)]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    ring

/-- Every symmetric unimodal sequence on `Fin n` is a nonnegative linear combination
of centered interval indicators `symmInd n k` for `k < (n + 1) / 2`. -/
lemma symmUnimodal_decomp {n : ℕ} {f : Fin n → ℝ} (hf : SymmUnimodal n f) (i : Fin n) :
    f i = ∑ k ∈ range ((n + 1) / 2), decompCoeff f k * symmInd n k i := by
  set m : ℕ := min i.1 (n - 1 - i.1)
  have hm_lt : m < (n + 1) / 2 := by omega
  have hm_n : m < n := by omega
  have hfm : f i = f ⟨m, hm_n⟩ := by
    by_cases h : i.1 ≤ n - 1 - i.1
    · have : m = i.1 := Nat.min_eq_left h
      congr 1; ext; exact this.symm
    · have : m = n - 1 - i.1 := Nat.min_eq_right (by omega)
      rw [← hf.symm i]
      congr 1; ext; exact this.symm
  rw [hfm, ← sum_decompCoeff_range f m hm_n]
  have hsub : range (m + 1) ⊆ range ((n + 1) / 2) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ m := by simp only [Finset.mem_range] at hk; omega
    have hcond : k ≤ i.1 ∧ i.1 ≤ n - 1 - k := by omega
    simp [symmInd, hcond]
  · intro k hk hnot
    have hk' : m < k := by
      simp only [Finset.mem_range] at hk hnot; omega
    have hnotc : ¬ (k ≤ i.1 ∧ i.1 ≤ n - 1 - k) := by omega
    simp [symmInd, hnotc]

/-- Bilinearity of `corr` in the first argument. -/
lemma corr_sum_left {m n : ℕ} {ι : Type*} (S : Finset ι) (a : ι → ℝ) (F : ι → Fin m → ℝ)
    (g : Fin n → ℝ) (s : ℤ) :
    corr m n (fun i => ∑ k ∈ S, a k * F k i) g s =
      ∑ k ∈ S, a k * corr m n (F k) g s := by
  unfold corr
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  · simp

/-- Bilinearity of `corr` in the second argument. -/
lemma corr_sum_right {m n : ℕ} {ι : Type*} (S : Finset ι) (b : ι → ℝ) (f : Fin m → ℝ)
    (G : ι → Fin n → ℝ) (s : ℤ) :
    corr m n f (fun j => ∑ k ∈ S, b k * G k j) s =
      ∑ k ∈ S, b k * corr m n f (G k) s := by
  unfold corr
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · refine Finset.sum_congr rfl fun k _ => by ring
  · simp

/-- Indicator correlation counts the size of an integer interval intersection
(when `n > 0`). -/
lemma corr_symmInd_eq_card {m n a b : ℕ} (hn : 0 < n) (s : ℤ) :
    corr m n (symmInd m a) (symmInd n b) s =
      ((Finset.univ.filter fun i : Fin m =>
          a ≤ i.1 ∧ i.1 ≤ m - 1 - a ∧
          (b : ℤ) ≤ (i.1 : ℤ) + s ∧ (i.1 : ℤ) + s ≤ (n - 1 - b : ℕ)).card : ℝ) := by
  unfold corr symmInd
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : 0 ≤ (i.1 : ℤ) + s ∧ (i.1 : ℤ) + s < (n : ℤ)
  · rw [dite_eq_left_of_eq_true (eq_true h1)]
    have htoNat : (((i.1 : ℤ) + s).toNat : ℤ) = (i.1 : ℤ) + s := Int.toNat_of_nonneg h1.1
    split_ifs <;> try norm_num
    all_goals dsimp only at *
    all_goals exfalso; omega
  · rw [dite_eq_right_of_eq_false (eq_false h1)]
    split_ifs with hfull
    · exfalso; exact h1 ⟨by omega, by omega⟩
    · rfl

/-- Exact cardinality of `{i : Fin m | L ≤ i ∧ i ≤ R}` for integer bounds `L, R` inside `[0, m-1]`. -/
lemma card_fin_Icc_int (m : ℕ) (L R : ℤ) (hL0 : 0 ≤ L) (hRm : R < m) :
    ((Finset.univ.filter fun i : Fin m => L ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) ≤ R).card : ℤ) =
      max 0 (R - L + 1) := by
  by_cases hLR : L ≤ R
  · have hL : (L.toNat : ℤ) = L := Int.toNat_of_nonneg hL0
    have hR : (R.toNat : ℤ) = R := Int.toNat_of_nonneg (by omega)
    have hEq : (Finset.univ.filter fun i : Fin m => L ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) ≤ R) =
        (Finset.Icc L.toNat R.toNat).attach.map
          ⟨fun x => ⟨x.1, by
            have hx := Finset.mem_Icc.mp x.2
            omega⟩, fun x y h => Subtype.ext (congrArg Fin.val h)⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_Icc]
      constructor
      · intro hi
        exact ⟨i.1, ⟨by omega, by omega⟩, by ext; rfl⟩
      · rintro ⟨x, ⟨hx1, hx2⟩, hxi⟩
        have hxval : x = i.1 := congrArg Fin.val hxi
        omega
    rw [hEq, Finset.card_map, Finset.card_attach, Nat.card_Icc]
    have : max 0 (R - L + 1) = R - L + 1 := max_eq_right (by omega)
    rw [this]
    omega
  · have hEmpty : (Finset.univ.filter fun i : Fin m => L ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) ≤ R) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hEmpty, Finset.card_empty]
    have : max 0 (R - L + 1) = 0 := max_eq_left (by omega)
    omega

/-- Exact closed form of the indicator correlation `corr m n (symmInd m a) (symmInd n b) s`
for valid indices `a < (m + 1) / 2` and `b < (n + 1) / 2`. -/
lemma corr_symmInd_formula {m n a b : ℕ} (ha : a < (m + 1) / 2) (hb : b < (n + 1) / 2) (s : ℤ) :
    corr m n (symmInd m a) (symmInd n b) s =
      ((max 0 (min ((m - 1 - a : ℕ) : ℤ) ((n - 1 - b : ℕ) - s) -
          max (a : ℤ) ((b : ℤ) - s) + 1) : ℤ) : ℝ) := by
  have hn : 0 < n := by omega
  rw [corr_symmInd_eq_card hn s]
  have hflt : (Finset.univ.filter fun i : Fin m =>
      a ≤ i.1 ∧ i.1 ≤ m - 1 - a ∧
      (b : ℤ) ≤ (i.1 : ℤ) + s ∧ (i.1 : ℤ) + s ≤ (n - 1 - b : ℕ)) =
      (Finset.univ.filter fun i : Fin m =>
      max (a : ℤ) ((b : ℤ) - s) ≤ (i.1 : ℤ) ∧
      (i.1 : ℤ) ≤ min ((m - 1 - a : ℕ) : ℤ) ((n - 1 - b : ℕ) - s)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, max_le_iff, le_min_iff]
    omega
  rw [hflt]
  have hL0 : 0 ≤ max (a : ℤ) ((b : ℤ) - s) := le_trans (Nat.cast_nonneg a) (le_max_left _ _)
  have hRm : min ((m - 1 - a : ℕ) : ℤ) ((n - 1 - b : ℕ) - s) < m :=
    lt_of_le_of_lt (min_le_left _ _) (by omega)
  have hcard := card_fin_Icc_int m _ _ hL0 hRm
  exact_mod_cast hcard

/-- For centered indicators of the same length `n`, the correlation at shift `s` is
monotonically non-increasing in `|s|`. -/
lemma corr_symmInd_same_mono {n a b : ℕ} (ha : a < (n + 1) / 2) (hb : b < (n + 1) / 2)
    {s t : ℤ} (hst : |t| ≤ |s|) :
    corr n n (symmInd n a) (symmInd n b) s ≤ corr n n (symmInd n a) (symmInd n b) t := by
  rw [corr_symmInd_formula ha hb s, corr_symmInd_formula ha hb t]
  exact_mod_cast (show max (0 : ℤ) (min ((n - 1 - a : ℕ) : ℤ) ((n - 1 - b : ℕ) - s) -
      max (a : ℤ) ((b : ℤ) - s) + 1) ≤
      max 0 (min ((n - 1 - a : ℕ) : ℤ) ((n - 1 - b : ℕ) - t) -
      max (a : ℤ) ((b : ℤ) - t) + 1) by
    rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht <;>
      simp only [abs_of_nonneg, abs_of_nonpos, *] at hst <;> omega)

/-- For centered indicators of lengths `ℓ` and `ℓ + 1`, correlation at any shift `s`
is bounded above by its value at `s = 0` (and equals its value at `s = 1`). -/
lemma corr_symmInd_shifted_le_zero {ℓ a b : ℕ} (ha : a < (ℓ + 1) / 2) (hb : b < (ℓ + 2) / 2)
    (s : ℤ) :
    corr ℓ (ℓ + 1) (symmInd ℓ a) (symmInd (ℓ + 1) b) s ≤
      corr ℓ (ℓ + 1) (symmInd ℓ a) (symmInd (ℓ + 1) b) 0 := by
  rw [corr_symmInd_formula ha hb s, corr_symmInd_formula ha hb 0]
  exact_mod_cast (show max (0 : ℤ) (min ((ℓ - 1 - a : ℕ) : ℤ) ((ℓ + 1 - 1 - b : ℕ) - s) -
      max (a : ℤ) ((b : ℤ) - s) + 1) ≤
      max 0 (min ((ℓ - 1 - a : ℕ) : ℤ) ((ℓ + 1 - 1 - b : ℕ) - 0) -
      max (a : ℤ) ((b : ℤ) - 0) + 1) by omega)

lemma corr_symmInd_shifted_one_eq_zero {ℓ a b : ℕ} (ha : a < (ℓ + 1) / 2) (hb : b < (ℓ + 2) / 2) :
    corr ℓ (ℓ + 1) (symmInd ℓ a) (symmInd (ℓ + 1) b) 1 =
      corr ℓ (ℓ + 1) (symmInd ℓ a) (symmInd (ℓ + 1) b) 0 := by
  rw [corr_symmInd_formula ha hb 1, corr_symmInd_formula ha hb 0]
  exact_mod_cast (show max (0 : ℤ) (min ((ℓ - 1 - a : ℕ) : ℤ) ((ℓ + 1 - 1 - b : ℕ) - 1) -
      max (a : ℤ) ((b : ℤ) - 1) + 1) =
      max 0 (min ((ℓ - 1 - a : ℕ) : ℤ) ((ℓ + 1 - 1 - b : ℕ) - 0) -
      max (a : ℤ) ((b : ℤ) - 0) + 1) by omega)

/-- **Autocorrelation monotonicity (same length)**: if `f, g` are symmetric unimodal on `Fin n`
and `|t| ≤ |s|`, then `corr n n f g s ≤ corr n n f g t`. -/
theorem corr_same_mono {n : ℕ} {f g : Fin n → ℝ}
    (hf : SymmUnimodal n f) (hg : SymmUnimodal n g) {s t : ℤ} (hst : |t| ≤ |s|) :
    corr n n f g s ≤ corr n n f g t := by
  have hf_eq : f = fun i => ∑ a ∈ range ((n + 1) / 2), decompCoeff f a * symmInd n a i :=
    funext (symmUnimodal_decomp hf)
  have hg_eq : g = fun j => ∑ b ∈ range ((n + 1) / 2), decompCoeff g b * symmInd n b j :=
    funext (symmUnimodal_decomp hg)
  conv_lhs => rw [hf_eq, hg_eq]
  conv_rhs => rw [hf_eq, hg_eq]
  simp_rw [corr_sum_left, corr_sum_right]
  refine Finset.sum_le_sum fun a ha => ?_
  refine mul_le_mul_of_nonneg_left ?_ (decompCoeff_nonneg hf (Finset.mem_range.mp ha))
  refine Finset.sum_le_sum fun b hb => ?_
  refine mul_le_mul_of_nonneg_left ?_ (decompCoeff_nonneg hg (Finset.mem_range.mp hb))
  exact corr_symmInd_same_mono (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hst

/-- **Autocorrelation symmetry (same length)**: `corr n n f g (-s) = corr n n f g s`. -/
theorem corr_same_neg {n : ℕ} {f g : Fin n → ℝ}
    (hf : SymmUnimodal n f) (hg : SymmUnimodal n g) (s : ℤ) :
    corr n n f g (-s) = corr n n f g s :=
  le_antisymm
    (corr_same_mono hf hg (by simp))
    (corr_same_mono hf hg (by simp))

/-- **Cross-correlation bound (lengths `ℓ` and `ℓ + 1`)**: for symmetric unimodal
`c : Fin ℓ → ℝ` and `d : Fin (ℓ + 1) → ℝ`, `corr ℓ (ℓ + 1) c d s ≤ corr ℓ (ℓ + 1) c d 0`
for every integer shift `s : ℤ`. -/
theorem corr_shifted_le_zero {ℓ : ℕ} {c : Fin ℓ → ℝ} {d : Fin (ℓ + 1) → ℝ}
    (hc : SymmUnimodal ℓ c) (hd : SymmUnimodal (ℓ + 1) d) (s : ℤ) :
    corr ℓ (ℓ + 1) c d s ≤ corr ℓ (ℓ + 1) c d 0 := by
  have hc_eq : c = fun i => ∑ a ∈ range ((ℓ + 1) / 2), decompCoeff c a * symmInd ℓ a i :=
    funext (symmUnimodal_decomp hc)
  have hd_eq : d = fun j => ∑ b ∈ range ((ℓ + 2) / 2), decompCoeff d b * symmInd (ℓ + 1) b j :=
    funext (symmUnimodal_decomp hd)
  conv_lhs => rw [hc_eq, hd_eq]
  conv_rhs => rw [hc_eq, hd_eq]
  simp_rw [corr_sum_left, corr_sum_right]
  refine Finset.sum_le_sum fun a ha => ?_
  refine mul_le_mul_of_nonneg_left ?_ (decompCoeff_nonneg hc (Finset.mem_range.mp ha))
  refine Finset.sum_le_sum fun b hb => ?_
  refine mul_le_mul_of_nonneg_left ?_ (decompCoeff_nonneg hd (Finset.mem_range.mp hb))
  exact corr_symmInd_shifted_le_zero (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) s

/-- **Cross-correlation midpoint equality**: `corr ℓ (ℓ + 1) c d 1 = corr ℓ (ℓ + 1) c d 0`. -/
theorem corr_shifted_one_eq_zero {ℓ : ℕ} {c : Fin ℓ → ℝ} {d : Fin (ℓ + 1) → ℝ}
    (hc : SymmUnimodal ℓ c) (hd : SymmUnimodal (ℓ + 1) d) :
    corr ℓ (ℓ + 1) c d 1 = corr ℓ (ℓ + 1) c d 0 := by
  have hc_eq : c = fun i => ∑ a ∈ range ((ℓ + 1) / 2), decompCoeff c a * symmInd ℓ a i :=
    funext (symmUnimodal_decomp hc)
  have hd_eq : d = fun j => ∑ b ∈ range ((ℓ + 2) / 2), decompCoeff d b * symmInd (ℓ + 1) b j :=
    funext (symmUnimodal_decomp hd)
  conv_lhs => rw [hc_eq, hd_eq]
  conv_rhs => rw [hc_eq, hd_eq]
  simp_rw [corr_sum_left, corr_sum_right]
  refine Finset.sum_congr rfl fun a ha => ?_
  congr 1
  refine Finset.sum_congr rfl fun b hb => ?_
  congr 1
  exact corr_symmInd_shifted_one_eq_zero (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)

/-- Nonnegativity of correlation for nonnegative sequences. -/
lemma corr_nonneg {m n : ℕ} {f : Fin m → ℝ} {g : Fin n → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j) (s : ℤ) :
    0 ≤ corr m n f g s := by
  unfold corr
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs with h
  · exact mul_nonneg (hf i) (hg _)
  · exact le_rfl

/-- Explicit expressions of `corr` at shifts `0` and `1`. -/
lemma corr_same_zero {n : ℕ} (f : Fin n → ℝ) :
    corr n n f f 0 = ∑ i : Fin n, f i ^ 2 := by
  unfold corr
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : 0 ≤ (i.1 : ℤ) + 0 ∧ (i.1 : ℤ) + 0 < (n : ℤ) := by omega
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have hi : (⟨((i.1 : ℤ) + 0).toNat, by omega⟩ : Fin n) = i := by ext; simp
  rw [hi, sq]

lemma corr_same_one {n : ℕ} (f : Fin n → ℝ) :
    corr n n f f 1 = ∑ i : Fin (n - 1), f ⟨i.1, by omega⟩ * f ⟨i.1 + 1, by omega⟩ := by
  cases n with
  | zero => simp [corr]
  | succ m =>
    unfold corr
    rw [Fin.sum_univ_castSucc]
    have hlast : (if h : 0 ≤ ((Fin.last m).1 : ℤ) + 1 ∧ ((Fin.last m).1 : ℤ) + 1 < ((m + 1 : ℕ) : ℤ)
        then f (Fin.last m) * f ⟨(((Fin.last m).1 : ℤ) + 1).toNat, by omega⟩ else 0) = 0 := by
      have hneg : ¬ (0 ≤ ((Fin.last m).1 : ℤ) + 1 ∧ ((Fin.last m).1 : ℤ) + 1 < ((m + 1 : ℕ) : ℤ)) := by
        simp
      rw [dite_eq_right_of_eq_false (eq_false hneg)]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : 0 ≤ ((i.castSucc).1 : ℤ) + 1 ∧ ((i.castSucc).1 : ℤ) + 1 < ((m + 1 : ℕ) : ℤ) := by
      simp; omega
    rw [dite_eq_left_of_eq_true (eq_true h)]
    have h1 : i.castSucc = (⟨i.1, by omega⟩ : Fin (m + 1)) := by ext; rfl
    have h2 : (⟨((i.castSucc.1 : ℤ) + 1).toNat, by omega⟩ : Fin (m + 1)) = ⟨i.1 + 1, by omega⟩ := by
      ext; simp
    exact congrArg₂ (· * ·) (congrArg f h1) (congrArg f h2)

lemma corr_shifted_zero {ℓ : ℕ} (c : Fin ℓ → ℝ) (d : Fin (ℓ + 1) → ℝ) :
    corr ℓ (ℓ + 1) c d 0 = ∑ i : Fin ℓ, c i * d ⟨i.1, by omega⟩ := by
  unfold corr
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : 0 ≤ (i.1 : ℤ) + 0 ∧ (i.1 : ℤ) + 0 < ((ℓ + 1 : ℕ) : ℤ) := by omega
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have h2 : (⟨((i.1 : ℤ) + 0).toNat, by omega⟩ : Fin (ℓ + 1)) = ⟨i.1, by omega⟩ := by ext; simp
  rw [h2]

/-- Reversed correlation identity: `corr n m g f s = corr m n f g (-s)`. -/
lemma corr_swap (m n : ℕ) (f : Fin m → ℝ) (g : Fin n → ℝ) (s : ℤ) :
    corr n m g f s = corr m n f g (-s) := by
  unfold corr
  refine Finset.sum_bij_ne_zero
    (fun j _ hj =>
      have h : 0 ≤ (j.1 : ℤ) + s ∧ (j.1 : ℤ) + s < (m : ℤ) := by
        by_contra hc
        rw [dite_eq_right_of_eq_false (eq_false hc)] at hj
        exact hj rfl
      ⟨((j.1 : ℤ) + s).toNat, by omega⟩)
    (fun _ _ _ => Finset.mem_univ _)
    (fun j₁ _ hj₁ j₂ _ hj₂ heq => by
      have h₁ : 0 ≤ (j₁.1 : ℤ) + s ∧ (j₁.1 : ℤ) + s < (m : ℤ) := by
        by_contra hc; rw [dite_eq_right_of_eq_false (eq_false hc)] at hj₁; exact hj₁ rfl
      have h₂ : 0 ≤ (j₂.1 : ℤ) + s ∧ (j₂.1 : ℤ) + s < (m : ℤ) := by
        by_contra hc; rw [dite_eq_right_of_eq_false (eq_false hc)] at hj₂; exact hj₂ rfl
      have hv := congrArg Fin.val heq
      dsimp at hv
      ext; omega)
    (fun i _ hi => by
      have h : 0 ≤ (i.1 : ℤ) + (-s) ∧ (i.1 : ℤ) + (-s) < (n : ℤ) := by
        by_contra hc; rw [dite_eq_right_of_eq_false (eq_false hc)] at hi; exact hi rfl
      refine ⟨⟨((i.1 : ℤ) + (-s)).toNat, by omega⟩, Finset.mem_univ _, ?_, ?_⟩
      · have h' : 0 ≤ ((((i.1 : ℤ) + (-s)).toNat : ℤ) + s) ∧
            ((((i.1 : ℤ) + (-s)).toNat : ℤ) + s) < (m : ℤ) := by omega
        rw [dite_eq_left_of_eq_true (eq_true h)] at hi
        rw [dite_eq_left_of_eq_true (eq_true h')]
        have hi' : (⟨((((i.1 : ℤ) + (-s)).toNat : ℤ) + s).toNat, by omega⟩ : Fin m) = i := by
          ext; dsimp; omega
        rw [hi', mul_comm]
        exact hi
      · ext; dsimp; omega)
    (fun j _ hj => by
      have h : 0 ≤ (j.1 : ℤ) + s ∧ (j.1 : ℤ) + s < (m : ℤ) := by
        by_contra hc; rw [dite_eq_right_of_eq_false (eq_false hc)] at hj; exact hj rfl
      have h' : 0 ≤ ((((j.1 : ℤ) + s).toNat : ℤ) + (-s)) ∧
          ((((j.1 : ℤ) + s).toNat : ℤ) + (-s)) < (n : ℤ) := by omega
      change (if h1 : 0 ≤ (j.1 : ℤ) + s ∧ (j.1 : ℤ) + s < (m : ℤ) then
          g j * f ⟨((j.1 : ℤ) + s).toNat, by omega⟩ else 0) =
        (if h2 : 0 ≤ ((((j.1 : ℤ) + s).toNat : ℤ) + (-s)) ∧
            ((((j.1 : ℤ) + s).toNat : ℤ) + (-s)) < (n : ℤ) then
          f ⟨((j.1 : ℤ) + s).toNat, by omega⟩ *
            g ⟨((((j.1 : ℤ) + s).toNat : ℤ) + (-s)).toNat, by omega⟩ else 0)
      rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h')]
      have hj' : (⟨((((j.1 : ℤ) + s).toNat : ℤ) + (-s)).toNat, by omega⟩ : Fin n) = j := by
        ext; dsimp; omega
      rw [hj', mul_comm])

end SpectralGapDiscovery
