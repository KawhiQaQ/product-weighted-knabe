import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Discrete Sharp Sobolev–Variance Inequality and Product-Weight Optimality

This file proves two new quantitative results:

1. **Discrete Sharp Sobolev–Variance Inequality (`discrete_sobolev_variance`)**:
   For every `ℓ ≥ 1` and every vector `c : Fin ℓ → ℝ` (with zero boundary values),
   `2 * (ℓ + 1) * (Q_c - A_c) * ((ℓ + 1) * Q_c - S_c ^ 2) ≥ Q_c ^ 2`.
   The constant `1` is asymptotically sharp as `ℓ → ∞`.

2. **Uniform Lower Bound for Product-Weighted Knabe Criteria (`product_threshold_lower_bound`)**:
   For every dimension `D ≥ 2`, box side `ℓ ≥ 1`, and ANY positive weight sequences
   `c : Fin ℓ → ℝ`, `d : Fin (ℓ + 1) → ℝ` satisfying `K₃ ≥ K₁` (without even assuming
   symmetry or unimodality),
   `gapThreshold D c d ≥ (ℓ / (ℓ + 1)) * (exp 1 / 2) * (D / (ℓ + 1) ^ 2) *`
     `exp (-(D - 1) * (2 * sqrt (exp 1 * D) / (ℓ + 1) + exp 1 * D / (ℓ + 1) ^ 2))`.

   In particular, for every fixed `D ≥ 2`, `liminf_{ℓ → ∞} inf_{c, d} ℓ² t_ℓ ≥ (e / 2) D`,
   proving that dimension-independent `O(1/ℓ²)` thresholds are impossible within the
   admissible product-weighting framework. Retaining the power of the squared mean gives
   the stronger fixed-dimensional lower coefficient `(D+1)^(D+1)/(2 D^D)` in
   `product_threshold_liminf_fixed_dimension`.
-/

namespace SpectralGapDiscovery

open Finset BigOperators

noncomputable section

/-! ### Fundamental Sequence Functionals and Knabe Coefficients -/

/-- Sum of weights `S(c) = ∑ c_i`. -/
def S_seq {n : ℕ} (c : Fin n → ℝ) : ℝ := ∑ i : Fin n, c i

/-- Sum of squared weights `Q(c) = ∑ c_i²`. -/
def Q_seq {n : ℕ} (c : Fin n → ℝ) : ℝ := ∑ i : Fin n, c i ^ 2

/-- Nearest-neighbor autocorrelation `A(c) = ∑_{i=0}^{n-2} c_i c_{i+1}`. -/
def A_seq {n : ℕ} (c : Fin n → ℝ) : ℝ :=
  ∑ i : Fin (n - 1), c ⟨i.1, by omega⟩ * c ⟨i.1 + 1, by omega⟩

/-- Cross inner product `P(c, d) = ∑_{i=0}^{ℓ-1} c_i d_i`. -/
def P_cd {ℓ : ℕ} (c : Fin ℓ → ℝ) (d : Fin (ℓ + 1) → ℝ) : ℝ :=
  ∑ i : Fin ℓ, c i * d ⟨i.1, by omega⟩

/-- Diagonal coefficient `K₀ = Q(c) Q(d)^{D-1}`. -/
def K0 (D : ℕ) {ℓ : ℕ} (c : Fin ℓ → ℝ) (d : Fin (ℓ + 1) → ℝ) : ℝ :=
  Q_seq c * Q_seq d ^ (D - 1)

/-- Collinear-adjacent coefficient `K₁ = A(c) Q(d)^{D-1}`. -/
def K1 (D : ℕ) {ℓ : ℕ} (c : Fin ℓ → ℝ) (d : Fin (ℓ + 1) → ℝ) : ℝ :=
  A_seq c * Q_seq d ^ (D - 1)

/-- Parallel-shifted coefficient `K₂ = Q(c) A(d) Q(d)^{D-2}`. -/
def K2 (D : ℕ) {ℓ : ℕ} (c : Fin ℓ → ℝ) (d : Fin (ℓ + 1) → ℝ) : ℝ :=
  Q_seq c * A_seq d * Q_seq d ^ (D - 2)

/-- Perpendicular-adjacent coefficient `K₃ = P(c, d)² Q(d)^{D-2}`. -/
def K3 (D : ℕ) {ℓ : ℕ} (c : Fin ℓ → ℝ) (d : Fin (ℓ + 1) → ℝ) : ℝ :=
  P_cd c d ^ 2 * Q_seq d ^ (D - 2)

/-- Averaged-weight normalization `K₄ = S(c)² S(d)^{2(D-1)} / (ℓ (ℓ + 1)^{D-1})`. -/
def K4 (D : ℕ) {ℓ : ℕ} (c : Fin ℓ → ℝ) (d : Fin (ℓ + 1) → ℝ) : ℝ :=
  S_seq c ^ 2 * S_seq d ^ (2 * (D - 1)) / ((ℓ : ℝ) * ((ℓ : ℝ) + 1) ^ (D - 1))

/-- Spectral gap prefactor `K₄ / K₃` in `γ_L ≥ (K₄ / K₃) (γ_ℓ - t_ℓ)`. -/
def gapPrefactor (D : ℕ) {ℓ : ℕ} (c : Fin ℓ → ℝ) (d : Fin (ℓ + 1) → ℝ) : ℝ :=
  K4 D c d / K3 D c d

/-- Local spectral gap threshold `t_ℓ = (K₀ + K₃ - 2 K₁) / K₄`. -/
def gapThreshold (D : ℕ) {ℓ : ℕ} (c : Fin ℓ → ℝ) (d : Fin (ℓ + 1) → ℝ) : ℝ :=
  (K0 D c d + K3 D c d - 2 * K1 D c d) / K4 D c d

/-! ### Zero-Padded Sequence and Discrete Dirichlet Form -/

/-- Zero-padded extension of `c : Fin ℓ → ℝ` to `ℕ`:
`cPad c 0 = 0`, `cPad c (i + 1) = c i` for `i < ℓ`, and `cPad c k = 0` for `k > ℓ`. -/
def cPad {ℓ : ℕ} (c : Fin ℓ → ℝ) (k : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ k ≤ ℓ then c ⟨k - 1, by omega⟩ else 0

lemma cPad_zero {ℓ : ℕ} (c : Fin ℓ → ℝ) : cPad c 0 = 0 := by simp [cPad]

lemma cPad_last {ℓ : ℕ} (c : Fin ℓ → ℝ) : cPad c (ℓ + 1) = 0 := by
  unfold cPad
  rw [dite_eq_right_of_eq_false (eq_false (by omega))]

lemma cPad_succ {ℓ : ℕ} (c : Fin ℓ → ℝ) (i : Fin ℓ) : cPad c (i.1 + 1) = c i := by
  unfold cPad
  have h : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ ℓ := by omega
  rw [dite_eq_left_of_eq_true (eq_true h)]
  congr 1

/-- Discrete Dirichlet bilinear form `∑_{k=0}^ℓ (x_{k+1} - x_k)(y_{k+1} - y_k)`
with zero boundary values. -/
def dirichletBilin {ℓ : ℕ} (x y : Fin ℓ → ℝ) : ℝ :=
  ∑ k ∈ range (ℓ + 1), (cPad x (k + 1) - cPad x k) * (cPad y (k + 1) - cPad y k)

/-- Summation by parts for the zero-boundary discrete Dirichlet bilinear form. -/
lemma dirichletBilin_eq_laplacian {ℓ : ℕ} (x y : Fin ℓ → ℝ) :
    dirichletBilin x y =
      ∑ i : Fin ℓ, x i * (2 * cPad y (i.1 + 1) - cPad y i.1 - cPad y (i.1 + 2)) := by
  unfold dirichletBilin
  have hsplit :
      ∑ k ∈ range (ℓ + 1), (cPad x (k + 1) - cPad x k) * (cPad y (k + 1) - cPad y k) =
      (∑ k ∈ range (ℓ + 1), cPad x (k + 1) * (cPad y (k + 1) - cPad y k)) -
      (∑ k ∈ range (ℓ + 1), cPad x k * (cPad y (k + 1) - cPad y k)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit]
  have h1 : ∑ k ∈ range (ℓ + 1), cPad x (k + 1) * (cPad y (k + 1) - cPad y k) =
      ∑ k ∈ range ℓ, cPad x (k + 1) * (cPad y (k + 1) - cPad y k) := by
    rw [Finset.sum_range_succ, cPad_last, zero_mul, add_zero]
  have h2 : ∑ k ∈ range (ℓ + 1), cPad x k * (cPad y (k + 1) - cPad y k) =
      ∑ k ∈ range ℓ, cPad x (k + 1) * (cPad y (k + 2) - cPad y (k + 1)) := by
    rw [Finset.sum_range_succ', cPad_zero, zero_mul, add_zero]
  rw [h1, h2, ← Finset.sum_sub_distrib,
    ← Fin.sum_univ_eq_sum_range (fun k =>
      cPad x (k + 1) * (cPad y (k + 1) - cPad y k) -
      cPad x (k + 1) * (cPad y (k + 2) - cPad y (k + 1))) ℓ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cPad_succ]
  ring

/-- The discrete Dirichlet energy equals `2 * (Q_seq c - A_seq c)`. -/
lemma dirichletBilin_self {ℓ : ℕ} (c : Fin ℓ → ℝ) :
    dirichletBilin c c = 2 * (Q_seq c - A_seq c) := by
  rw [dirichletBilin_eq_laplacian]
  have hterm : ∑ i : Fin ℓ, c i * (2 * cPad c (i.1 + 1) - cPad c i.1 - cPad c (i.1 + 2)) =
      2 * (∑ i : Fin ℓ, c i ^ 2) - (∑ i : Fin ℓ, c i * cPad c i.1) -
      (∑ i : Fin ℓ, c i * cPad c (i.1 + 2)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cPad_succ]; ring
  rw [hterm]
  have hleft : ∑ i : Fin ℓ, c i * cPad c i.1 = A_seq c := by
    cases ℓ with
    | zero => simp [A_seq]
    | succ m =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, cPad_zero, mul_zero, zero_add]
      unfold A_seq
      refine Finset.sum_congr rfl fun i _ => ?_
      have hp := cPad_succ c ⟨i.1, by omega⟩
      dsimp only at hp
      have hsucc : (i.succ).1 = i.1 + 1 := rfl
      rw [hsucc, hp, mul_comm]
      rfl
  have hright : ∑ i : Fin ℓ, c i * cPad c (i.1 + 2) = A_seq c := by
    cases ℓ with
    | zero => simp [A_seq]
    | succ m =>
      rw [Fin.sum_univ_castSucc]
      have hlast : c (Fin.last m) * cPad c ((Fin.last m).1 + 2) = 0 := by
        have : cPad c (m + 2) = 0 := by
          unfold cPad; rw [dite_eq_right_of_eq_false (eq_false (by omega))]
        change c (Fin.last m) * cPad c (m + 2) = 0
        rw [this, mul_zero]
      rw [hlast, add_zero]
      unfold A_seq
      refine Finset.sum_congr rfl fun i _ => ?_
      have hp := cPad_succ c ⟨i.1 + 1, by omega⟩
      dsimp only at hp
      have hcs : (i.castSucc).1 = i.1 := rfl
      rw [hcs, hp]
      rfl
  rw [hleft, hright]
  unfold Q_seq
  ring

lemma Q_sub_A_nonneg {ℓ : ℕ} (c : Fin ℓ → ℝ) : 0 ≤ Q_seq c - A_seq c := by
  have h := dirichletBilin_self c
  have hnn : 0 ≤ dirichletBilin c c := by
    unfold dirichletBilin
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
  linarith

lemma Q_sub_A_pos {ℓ : ℕ} (hℓ : 0 < ℓ) {c : Fin ℓ → ℝ} (hc : ∀ i, 0 < c i) :
    0 < Q_seq c - A_seq c := by
  have h := dirichletBilin_self c
  have h0 : 0 ∈ range (ℓ + 1) := Finset.mem_range.mpr (by omega)
  have hge : (cPad c 1 - cPad c 0) * (cPad c 1 - cPad c 0) ≤ dirichletBilin c c := by
    unfold dirichletBilin
    exact Finset.single_le_sum
      (f := fun k => (cPad c (k + 1) - cPad c k) * (cPad c (k + 1) - cPad c k))
      (fun k _ => mul_self_nonneg _) h0
  have hc1 : cPad c 1 = c ⟨0, hℓ⟩ := cPad_succ c ⟨0, hℓ⟩
  rw [hc1, cPad_zero, sub_zero] at hge
  have hpos : 0 < c ⟨0, hℓ⟩ * c ⟨0, hℓ⟩ := mul_pos (hc ⟨0, hℓ⟩) (hc ⟨0, hℓ⟩)
  linarith

/-- Elementary Cauchy–Schwarz inequality for finite sums: `(∑_{i ∈ s} f i)² ≤ |s| ∑_{i ∈ s} (f i)²`. -/
lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero.mp hs]; simp
  · have hcard : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
    set S : ℝ := ∑ j ∈ s, f j
    have hnn : 0 ≤ ∑ i ∈ s, ((s.card : ℝ) * f i - S) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hexp : ∑ i ∈ s, ((s.card : ℝ) * f i - S) ^ 2 =
        (s.card : ℝ) * ((s.card : ℝ) * (∑ i ∈ s, f i ^ 2) - S ^ 2) := by
      have hterm : ∀ i ∈ s, ((s.card : ℝ) * f i - S) ^ 2 =
          (s.card : ℝ) ^ 2 * f i ^ 2 - 2 * (s.card : ℝ) * S * f i + S ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      dsimp only [S]
      ring
    rw [hexp] at hnn
    nlinarith

lemma S_sq_le_mul_Q {n : ℕ} (c : Fin n → ℝ) : S_seq c ^ 2 ≤ (n : ℝ) * Q_seq c := by
  unfold S_seq Q_seq
  simpa using sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset (Fin n)) c

lemma Q_pos_of_pos {n : ℕ} (hn : 0 < n) {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) :
    0 < Q_seq c := by
  unfold Q_seq
  exact Finset.sum_pos (fun i _ => sq_pos_of_pos (hc i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

lemma S_pos_of_pos {n : ℕ} (hn : 0 < n) {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) :
    0 < S_seq c := by
  unfold S_seq
  exact Finset.sum_pos (fun i _ => hc i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-! ### Elementary Discrete Poincaré Inequality (Pure Cauchy–Schwarz) -/

/-- Telescoping sum from the left boundary `0` to `i + 1`. -/
lemma sum_diff_left {ℓ : ℕ} (c : Fin ℓ → ℝ) (i : Fin ℓ) :
    ∑ k ∈ range (i.1 + 1), (cPad c (k + 1) - cPad c k) = c i := by
  rw [Finset.sum_range_sub (cPad c) (i.1 + 1), cPad_succ, cPad_zero, sub_zero]

/-- Telescoping sum from `i + 1` to the right boundary `ℓ + 1`. -/
lemma sum_diff_right {ℓ : ℕ} (c : Fin ℓ → ℝ) (i : Fin ℓ) :
    ∑ k ∈ Ico (i.1 + 1) (ℓ + 1), (cPad c (k + 1) - cPad c k) = - c i := by
  rw [Finset.sum_Ico_eq_sum_range]
  have h := Finset.sum_range_sub (fun m => cPad c (i.1 + 1 + m)) (ℓ + 1 - (i.1 + 1))
  have h1 : i.1 + 1 + (ℓ + 1 - (i.1 + 1)) = ℓ + 1 := by omega
  have h2 : ∑ k ∈ range (ℓ + 1 - (i.1 + 1)),
      (cPad c (i.1 + 1 + k + 1) - cPad c (i.1 + 1 + k)) =
      cPad c (ℓ + 1) - cPad c (i.1 + 1) := by
    simpa only [Nat.add_assoc, h1, add_zero] using h
  rw [h2, cPad_last, cPad_succ, zero_sub]

/-- Elementary discrete Poincaré bound: `4 * Q_c ≤ 2 * ℓ * (ℓ + 1) * (Q_c - A_c)`. -/
lemma discrete_poincare {ℓ : ℕ} (c : Fin ℓ → ℝ) :
    4 * Q_seq c ≤ 2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (Q_seq c - A_seq c) := by
  have hd_eq := dirichletBilin_self c
  have hpoint : ∀ i : Fin ℓ, 4 * c i ^ 2 ≤ ((ℓ : ℝ) + 1) * dirichletBilin c c := by
    intro i
    set SL := ∑ k ∈ range (i.1 + 1), (cPad c (k + 1) - cPad c k) ^ 2
    set SR := ∑ k ∈ Ico (i.1 + 1) (ℓ + 1), (cPad c (k + 1) - cPad c k) ^ 2
    have hsplit : dirichletBilin c c = SL + SR := by
      unfold dirichletBilin
      have hsq : ∀ k, (cPad c (k + 1) - cPad c k) * (cPad c (k + 1) - cPad c k) =
          (cPad c (k + 1) - cPad c k) ^ 2 := fun k => (sq _).symm
      simp_rw [hsq]
      rw [← Finset.sum_range_add_sum_Ico _ (show i.1 + 1 ≤ ℓ + 1 by omega)]
    have hL : c i ^ 2 ≤ ((i.1 : ℝ) + 1) * SL := by
      have hcs := sq_sum_le_card_mul_sum_sq' (range (i.1 + 1))
        (fun k => cPad c (k + 1) - cPad c k)
      rw [sum_diff_left, Finset.card_range, Nat.cast_add, Nat.cast_one] at hcs
      exact hcs
    have hR : c i ^ 2 ≤ ((ℓ : ℝ) - (i.1 : ℝ)) * SR := by
      have hcs := sq_sum_le_card_mul_sum_sq' (Ico (i.1 + 1) (ℓ + 1))
        (fun k => cPad c (k + 1) - cPad c k)
      rw [sum_diff_right, neg_sq, Nat.card_Ico] at hcs
      have hcast : ((ℓ + 1 - (i.1 + 1) : ℕ) : ℝ) = (ℓ : ℝ) - (i.1 : ℝ) := by
        have hi : i.1 < ℓ := i.2
        have : ℓ + 1 - (i.1 + 1) = ℓ - i.1 := by omega
        rw [this, Nat.cast_sub (le_of_lt hi)]
      rw [hcast] at hcs
      exact hcs
    have ha : (0 : ℝ) < (i.1 : ℝ) + 1 := by positivity
    have hb : (0 : ℝ) < (ℓ : ℝ) - (i.1 : ℝ) := by
      have : (i.1 : ℝ) < (ℓ : ℝ) := Nat.cast_lt.mpr i.2
      linarith
    have hSL : c i ^ 2 / ((i.1 : ℝ) + 1) ≤ SL := (div_le_iff₀ ha).mpr (by linarith)
    have hSR : c i ^ 2 / ((ℓ : ℝ) - (i.1 : ℝ)) ≤ SR := (div_le_iff₀ hb).mpr (by linarith)
    have hsum : c i ^ 2 / ((i.1 : ℝ) + 1) + c i ^ 2 / ((ℓ : ℝ) - (i.1 : ℝ)) ≤
        dirichletBilin c c := by linarith
    have hab : ((i.1 : ℝ) + 1) * ((ℓ : ℝ) - (i.1 : ℝ)) ≤ (((ℓ : ℝ) + 1) / 2) ^ 2 := by
      nlinarith [sq_nonneg (((i.1 : ℝ) + 1) - ((ℓ : ℝ) - (i.1 : ℝ)))]
    have hprod_pos : 0 < ((i.1 : ℝ) + 1) * ((ℓ : ℝ) - (i.1 : ℝ)) := mul_pos ha hb
    have hfrac : 4 / ((ℓ : ℝ) + 1) ≤ 1 / ((i.1 : ℝ) + 1) + 1 / ((ℓ : ℝ) - (i.1 : ℝ)) := by
      rw [one_div_add_one_div (ne_of_gt ha) (ne_of_gt hb)]
      have hnum : ((i.1 : ℝ) + 1) + ((ℓ : ℝ) - (i.1 : ℝ)) = (ℓ : ℝ) + 1 := by ring
      rw [hnum, div_le_div_iff₀ (by positivity) hprod_pos]
      nlinarith
    have hci : 0 ≤ c i ^ 2 := sq_nonneg _
    have hmul : 4 / ((ℓ : ℝ) + 1) * c i ^ 2 ≤ dirichletBilin c c := by
      calc 4 / ((ℓ : ℝ) + 1) * c i ^ 2
          ≤ (1 / ((i.1 : ℝ) + 1) + 1 / ((ℓ : ℝ) - (i.1 : ℝ))) * c i ^ 2 :=
            mul_le_mul_of_nonneg_right hfrac hci
        _ = c i ^ 2 / ((i.1 : ℝ) + 1) + c i ^ 2 / ((ℓ : ℝ) - (i.1 : ℝ)) := by ring
        _ ≤ dirichletBilin c c := hsum
    have hpos1 : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
    have := mul_le_mul_of_nonneg_left hmul (le_of_lt hpos1)
    field_simp [ne_of_gt hpos1] at this
    linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin ℓ))) fun i _ => hpoint i
  simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  unfold Q_seq at hd_eq ⊢
  rw [hd_eq] at hsum
  linarith

/-! ### Discrete Helmholtz Master Inequality -/

/-- Exact discrete Helmholtz solution `u_i = (1/μ)(1 - (r^{i+1} + r^{ℓ-i}) / (1 + r^{ℓ+1}))`,
where `μ = (1 - r)² / r`. -/
def uHelm (ℓ : ℕ) (r : ℝ) (i : Fin ℓ) : ℝ :=
  (r / (1 - r) ^ 2) * (1 - (r ^ (i.1 + 1) + r ^ (ℓ - i.1)) / (1 + r ^ (ℓ + 1)))

lemma uHelm_pad_eq {ℓ : ℕ} {r : ℝ} (hr : 0 < r) (k : ℕ) (hk : k ≤ ℓ + 1) :
    cPad (uHelm ℓ r) k =
      (r / (1 - r) ^ 2) * (1 - (r ^ k + r ^ (ℓ + 1 - k)) / (1 + r ^ (ℓ + 1))) := by
  have hd : 1 + r ^ (ℓ + 1) ≠ 0 := by positivity
  by_cases h0 : k = 0
  · subst h0
    rw [cPad_zero]
    simp only [pow_zero, Nat.sub_zero, div_self hd, sub_self, mul_zero]
  · by_cases hl : k = ℓ + 1
    · subst hl
      rw [cPad_last]
      simp only [Nat.sub_self, pow_zero]
      rw [add_comm (r ^ (ℓ + 1)) 1, div_self hd, sub_self, mul_zero]
    · unfold cPad
      have hmid : 1 ≤ k ∧ k ≤ ℓ := by omega
      rw [dite_eq_left_of_eq_true (eq_true hmid)]
      unfold uHelm
      have h1 : k - 1 + 1 = k := by omega
      have h2 : ℓ - (k - 1) = ℓ + 1 - k := by omega
      dsimp only
      rw [h1, h2]

/-- `uHelm ℓ r` solves the discrete Helmholtz equation `(-Δ + μ) u = 1` with `μ = (1 - r)² / r`. -/
lemma uHelm_helmholtz {ℓ : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (i : Fin ℓ) :
    2 * cPad (uHelm ℓ r) (i.1 + 1) - cPad (uHelm ℓ r) i.1 - cPad (uHelm ℓ r) (i.1 + 2) +
      ((1 - r) ^ 2 / r) * uHelm ℓ r i = 1 := by
  rw [uHelm_pad_eq hr0 (i.1 + 1) (by omega),
      uHelm_pad_eq hr0 i.1 (by omega),
      uHelm_pad_eq hr0 (i.1 + 2) (by omega)]
  unfold uHelm
  set m : ℕ := ℓ - 1 - i.1
  have hm0 : ℓ + 1 - (i.1 + 2) = m := by omega
  have hm1 : ℓ + 1 - (i.1 + 1) = m + 1 := by omega
  have hm2 : ℓ + 1 - i.1 = m + 2 := by omega
  have hm3 : ℓ - i.1 = m + 1 := by omega
  rw [hm0, hm1, hm2, hm3]
  have h1r : 1 - r ≠ 0 := by linarith
  have hrne : r ≠ 0 := ne_of_gt hr0
  have hd : 1 + r ^ (ℓ + 1) ≠ 0 := by positivity
  simp only [pow_succ]
  field_simp [h1r, hrne, hd]
  ring

/-- Geometric boundary-layer sum `G₁(ℓ, r) = 2 r (1 - r^ℓ) / ((1 - r)(1 + r^{ℓ+1}))`. -/
def G1_geom (ℓ : ℕ) (r : ℝ) : ℝ :=
  2 * r * (1 - r ^ ℓ) / ((1 - r) * (1 + r ^ (ℓ + 1)))

lemma sum_pow_succ (ℓ : ℕ) {r : ℝ} (hr1 : r ≠ 1) :
    ∑ i : Fin ℓ, r ^ (i.1 + 1) = r * (1 - r ^ ℓ) / (1 - r) := by
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.symm
  induction ℓ with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hcs : ∀ i : Fin n, (i.castSucc).1 = i.1 := fun _ => rfl
    simp_rw [hcs]
    rw [ih]
    have hlast : (Fin.last n).1 = n := rfl
    rw [hlast]
    field_simp [h1r]
    ring

lemma sum_pow_rev (ℓ : ℕ) {r : ℝ} (hr1 : r ≠ 1) :
    ∑ i : Fin ℓ, r ^ (ℓ - i.1) = r * (1 - r ^ ℓ) / (1 - r) := by
  have heq : ∑ i : Fin ℓ, r ^ (ℓ - i.1) = ∑ i : Fin ℓ, r ^ (i.1 + 1) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    congr 1
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [heq, sum_pow_succ ℓ hr1]

/-- Exact sum of the discrete Helmholtz solution `uHelm ℓ r`. -/
lemma sum_uHelm (ℓ : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    S_seq (uHelm ℓ r) = (r / (1 - r) ^ 2) * ((ℓ : ℝ) - G1_geom ℓ r) := by
  unfold S_seq uHelm G1_geom
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  congr 1
  have hdiv : ∑ i : Fin ℓ, (r ^ (i.1 + 1) + r ^ (ℓ - i.1)) / (1 + r ^ (ℓ + 1)) =
      ((∑ i : Fin ℓ, r ^ (i.1 + 1)) + (∑ i : Fin ℓ, r ^ (ℓ - i.1))) / (1 + r ^ (ℓ + 1)) := by
    rw [← Finset.sum_div, Finset.sum_add_distrib]
  rw [hdiv, sum_pow_succ ℓ (ne_of_lt hr1), sum_pow_rev ℓ (ne_of_lt hr1)]
  have h1r : 1 - r ≠ 0 := by linarith
  have hd : 1 + r ^ (ℓ + 1) ≠ 0 := by positivity
  field_simp [h1r, hd]
  ring

/-- Quadratic discriminant lemma: if `A + 2 B t + C t² ≥ 0` for all `t : ℝ` and `C ≥ 0`,
then `B² ≤ A C`. -/
lemma sq_le_mul_of_quad_nonneg {A B C : ℝ} (hC : 0 ≤ C)
    (hquad : ∀ t : ℝ, 0 ≤ A + 2 * B * t + C * t ^ 2) : B ^ 2 ≤ A * C := by
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · have hB0 : B = 0 := by
      by_contra hB
      have h := hquad (-(A + 1) / (2 * B))
      have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hB
      have hsimp : A + 2 * B * (-(A + 1) / (2 * B)) + 0 * (-(A + 1) / (2 * B)) ^ 2 = -1 := by
        field_simp [h2B]; ring
      linarith
    rw [hB0]; norm_num
  · have := hquad (-B / C)
    have hCne : C ≠ 0 := ne_of_gt hCpos
    have hmul := mul_nonneg (le_of_lt hCpos) this
    have hsimp : C * (A + 2 * B * (-B / C) + C * (-B / C) ^ 2) = A * C - B ^ 2 := by
      field_simp [hCne]; ring
    linarith

/-- Discrete Helmholtz master inequality: for every `r ∈ (0, 1)` and `c : Fin ℓ → ℝ`,
`S(c)² ≤ (2 r / (1 - r)² * (Q(c) - A(c)) + Q(c)) * (ℓ - G₁(ℓ, r))`. -/
lemma helmholtz_master_ineq {ℓ : ℕ} (c : Fin ℓ → ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    S_seq c ^ 2 ≤
      (2 * r / (1 - r) ^ 2 * (Q_seq c - A_seq c) + Q_seq c) * ((ℓ : ℝ) - G1_geom ℓ r) := by
  set μ : ℝ := (1 - r) ^ 2 / r
  set u : Fin ℓ → ℝ := uHelm ℓ r
  have hμ : 0 < μ := by positivity
  have h1r : 1 - r ≠ 0 := by linarith
  have hrne : r ≠ 0 := ne_of_gt hr0
  set A : ℝ := dirichletBilin c c + μ * ∑ i : Fin ℓ, c i ^ 2
  set B : ℝ := dirichletBilin c u + μ * ∑ i : Fin ℓ, c i * u i
  set C : ℝ := dirichletBilin u u + μ * ∑ i : Fin ℓ, u i ^ 2
  have hCnn : 0 ≤ C := by
    have h1 : 0 ≤ dirichletBilin u u :=
      Finset.sum_nonneg fun k _ => mul_self_nonneg _
    have h2 : 0 ≤ ∑ i : Fin ℓ, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith
  have hquad : ∀ t : ℝ, 0 ≤ A + 2 * B * t + C * t ^ 2 := by
    intro t
    have hD : 0 ≤ dirichletBilin (fun i => c i + t * u i) (fun i => c i + t * u i) :=
      Finset.sum_nonneg fun k _ => mul_self_nonneg _
    have hL2 : 0 ≤ ∑ i : Fin ℓ, (c i + t * u i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hpad : ∀ k, cPad (fun i => c i + t * u i) k = cPad c k + t * cPad u k := by
      intro k; unfold cPad; split_ifs <;> ring
    have hD_exp : dirichletBilin (fun i => c i + t * u i) (fun i => c i + t * u i) =
        dirichletBilin c c + 2 * t * dirichletBilin c u + t ^ 2 * dirichletBilin u u := by
      unfold dirichletBilin
      simp_rw [hpad]
      have : ∀ k, ((cPad c (k + 1) + t * cPad u (k + 1)) - (cPad c k + t * cPad u k)) *
          ((cPad c (k + 1) + t * cPad u (k + 1)) - (cPad c k + t * cPad u k)) =
          (cPad c (k + 1) - cPad c k) * (cPad c (k + 1) - cPad c k) +
          2 * t * ((cPad c (k + 1) - cPad c k) * (cPad u (k + 1) - cPad u k)) +
          t ^ 2 * ((cPad u (k + 1) - cPad u k) * (cPad u (k + 1) - cPad u k)) := fun k => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hL2_exp : ∑ i : Fin ℓ, (c i + t * u i) ^ 2 =
        (∑ i : Fin ℓ, c i ^ 2) + 2 * t * (∑ i : Fin ℓ, c i * u i) +
        t ^ 2 * (∑ i : Fin ℓ, u i ^ 2) := by
      have : ∀ i : Fin ℓ, (c i + t * u i) ^ 2 =
          c i ^ 2 + 2 * t * (c i * u i) + t ^ 2 * u i ^ 2 := fun i => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    have htot : 0 ≤ dirichletBilin (fun i => c i + t * u i) (fun i => c i + t * u i) +
        μ * ∑ i : Fin ℓ, (c i + t * u i) ^ 2 := by nlinarith
    rw [hD_exp, hL2_exp] at htot
    dsimp only [A, B, C]
    linarith
  have hcs : B ^ 2 ≤ A * C := sq_le_mul_of_quad_nonneg hCnn hquad
  -- Evaluate B = S_seq c and C = S_seq u via (-Δ + μ) u = 1
  have hBu : ∀ x : Fin ℓ → ℝ, dirichletBilin x u + μ * ∑ i : Fin ℓ, x i * u i = S_seq x := by
    intro x
    rw [dirichletBilin_eq_laplacian, Finset.mul_sum, ← Finset.sum_add_distrib]
    unfold S_seq
    refine Finset.sum_congr rfl fun i _ => ?_
    have hhelm := uHelm_helmholtz hr0 hr1 i
    have hstep : x i * (2 * cPad u (i.1 + 1) - cPad u i.1 - cPad u (i.1 + 2)) + μ * (x i * u i) =
        x i * (2 * cPad u (i.1 + 1) - cPad u i.1 - cPad u (i.1 + 2) + μ * u i) := by ring
    rw [hstep, hhelm, mul_one]
  have hB_eq : B = S_seq c := hBu c
  have hC_eq : C = (r / (1 - r) ^ 2) * ((ℓ : ℝ) - G1_geom ℓ r) := by
    have hsq : ∑ i : Fin ℓ, u i ^ 2 = ∑ i : Fin ℓ, u i * u i := by
      refine Finset.sum_congr rfl fun i _ => sq _
    change dirichletBilin u u + μ * ∑ i : Fin ℓ, u i ^ 2 = _
    rw [hsq, hBu u, sum_uHelm ℓ hr0 hr1]
  have hA_eq : A = 2 * (Q_seq c - A_seq c) + μ * Q_seq c := by
    dsimp only [A]
    rw [dirichletBilin_self]
    rfl
  rw [hB_eq, hA_eq, hC_eq] at hcs
  have hrhs : (2 * (Q_seq c - A_seq c) + μ * Q_seq c) *
      ((r / (1 - r) ^ 2) * ((ℓ : ℝ) - G1_geom ℓ r)) =
      (2 * r / (1 - r) ^ 2 * (Q_seq c - A_seq c) + Q_seq c) * ((ℓ : ℝ) - G1_geom ℓ r) := by
    dsimp only [μ]
    field_simp [h1r, hrne]
  linarith

/-- Exact algebraic identity `1 + G₁(ℓ, r) = ((1 + r)/(1 - r)) ((1 - r^{ℓ+1})/(1 + r^{ℓ+1}))`. -/
lemma one_add_G1_geom (ℓ : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    1 + G1_geom ℓ r = ((1 + r) / (1 - r)) * ((1 - r ^ (ℓ + 1)) / (1 + r ^ (ℓ + 1))) := by
  unfold G1_geom
  have h1r : 1 - r ≠ 0 := by linarith
  have hd : 1 + r ^ (ℓ + 1) ≠ 0 := by positivity
  rw [pow_succ]
  field_simp [h1r, hd]
  ring

/-- Second-order binomial lower bound for `(1 + u)^n` with `u ≥ 0`. -/
lemma one_add_pow_ge_quad (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    1 + (n : ℝ) * u + (n : ℝ) * ((n : ℝ) - 1) / 2 * u ^ 2 ≤ (1 + u) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (1 + u) k, Nat.cast_add, Nat.cast_one]
    have h1 : (1 + (k : ℝ) * u + (k : ℝ) * ((k : ℝ) - 1) / 2 * u ^ 2) * (1 + u) ≤
        (1 + u) ^ k * (1 + u) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 1 + ((k : ℝ) + 1) * u + ((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / 2 * u ^ 2 ≤
        (1 + (k : ℝ) * u + (k : ℝ) * ((k : ℝ) - 1) / 2 * u ^ 2) * (1 + u) := by
      have hk2 : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
        cases k with
        | zero => simp
        | succ m =>
          have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          rw [Nat.cast_add, Nat.cast_one]
          nlinarith
      nlinarith [pow_nonneg hu 3]
    linarith

/-- **Theorem 3A (Discrete Sharp Sobolev–Variance Inequality)**:
For every `ℓ ≥ 1` and every vector `c : Fin ℓ → ℝ` (with zero boundary values),
`2 * (ℓ + 1) * (Q_c - A_c) * ((ℓ + 1) * Q_c - S_c²) ≥ Q_c²`.
The constant `1` is asymptotically sharp as `ℓ → ∞`. -/
theorem discrete_sobolev_variance {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (c : Fin ℓ → ℝ) :
    Q_seq c ^ 2 ≤
      2 * ((ℓ : ℝ) + 1) * (Q_seq c - A_seq c) * (((ℓ : ℝ) + 1) * Q_seq c - S_seq c ^ 2) := by
  have hQnn : 0 ≤ Q_seq c := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases eq_or_lt_of_le hQnn with hQ0 | hQpos
  · have hQA : 0 ≤ Q_seq c - A_seq c := Q_sub_A_nonneg c
    have hvar : 0 ≤ ((ℓ : ℝ) + 1) * Q_seq c - S_seq c ^ 2 := by
      have hS := S_sq_le_mul_Q c
      nlinarith
    rw [← hQ0]
    rw [← hQ0] at hQA hvar
    have hℓ1 : (0 : ℝ) ≤ (ℓ : ℝ) + 1 := by positivity
    simpa only [sq, zero_mul] using
      mul_nonneg (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hℓ1) hQA) hvar
  · have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
    have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) + 1 := by linarith
    have hpoinc := discrete_poincare c
    set u : ℝ := 2 * ((ℓ : ℝ) + 1) * (Q_seq c - A_seq c) / Q_seq c
    have hlu : 4 ≤ (ℓ : ℝ) * u := by
      dsimp only [u]
      rw [mul_div_assoc', le_div_iff₀ hQpos]
      linarith
    have hu_pos : 0 < u := by nlinarith
    have huQ : Q_seq c * u = 2 * ((ℓ : ℝ) + 1) * (Q_seq c - A_seq c) := by
      dsimp only [u]
      field_simp [ne_of_gt hQpos]
    set r : ℝ := 1 / (1 + u)
    have hr0 : 0 < r := by positivity
    have hr1 : r < 1 := by
      dsimp only [r]
      rw [div_lt_one (by linarith)]
      linarith
    have hmaster := helmholtz_master_ineq c hr0 hr1
    set G1 : ℝ := G1_geom ℓ r
    set P : ℝ := r ^ (ℓ + 1)
    have h1r_eq : 1 - r = u / (1 + u) := by
      dsimp only [r]
      field_simp [show 1 + u ≠ 0 by linarith]
      ring
    have h1G1 : 1 + G1 = ((2 + u) / u) * ((1 - P) / (1 + P)) := by
      dsimp only [G1, P]
      rw [one_add_G1_geom ℓ hr0 hr1]
      congr 1
      rw [h1r_eq]
      dsimp only [r]
      field_simp [show 1 + u ≠ 0 by linarith, ne_of_gt hu_pos]
      ring
    set M : ℝ := ((ℓ : ℝ) + 1) * u + ((ℓ : ℝ) + 1) * (ℓ : ℝ) / 2 * u ^ 2
    have hM_pos : 0 < M := by positivity
    have hM_fac : M = u * ((ℓ : ℝ) + 1) * (1 + (ℓ : ℝ) * u / 2) := by
      dsimp only [M]; ring
    have hbin : 1 + M ≤ (1 + u) ^ (ℓ + 1) := by
      have h := one_add_pow_ge_quad (ℓ + 1) (le_of_lt hu_pos)
      rw [Nat.cast_add, Nat.cast_one] at h
      dsimp only [M]
      linarith
    have hP_eq : P = 1 / (1 + u) ^ (ℓ + 1) := by
      dsimp only [P, r]
      rw [one_div_pow]
    have hP_le : P ≤ 1 / (1 + M) := by
      rw [hP_eq]
      exact one_div_le_one_div_of_le (by positivity) hbin
    have hP_pos : 0 < P := by positivity
    have hfrac_ge : M / (M + 2) ≤ (1 - P) / (1 + P) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hPM : P * (1 + M) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hP_le (show 0 ≤ 1 + M by positivity)
        rwa [one_div_mul_cancel (by positivity)] at this
      nlinarith
    have h1G1_ge : ((2 + u) / u) * (M / (M + 2)) ≤ 1 + G1 := by
      rw [h1G1]
      exact mul_le_mul_of_nonneg_left hfrac_ge (by positivity)
    have hcoeff : 2 * r / (1 - r) ^ 2 * (Q_seq c - A_seq c) =
        ((1 + u) / (u * ((ℓ : ℝ) + 1))) * Q_seq c := by
      have hrf : 2 * r / (1 - r) ^ 2 = 2 * (1 + u) / u ^ 2 := by
        rw [h1r_eq]
        dsimp only [r]
        field_simp [show 1 + u ≠ 0 by linarith, ne_of_gt hu_pos]
      have hQA : Q_seq c - A_seq c = Q_seq c * u / (2 * ((ℓ : ℝ) + 1)) := by
        rw [huQ]
        field_simp [ne_of_gt hℓ1_pos]
      rw [hrf, hQA]
      field_simp [ne_of_gt hu_pos, ne_of_gt hℓ1_pos]
    rw [hcoeff] at hmaster
    clear_value u r G1 P M
    have hcomb : ((u + (1 + u) / ((ℓ : ℝ) + 1)) * (1 + G1) - (1 + u)) * Q_seq c ≤
        u * (((ℓ : ℝ) + 1) * Q_seq c - S_seq c ^ 2) := by
      have hlG : (ℓ : ℝ) - G1 = ((ℓ : ℝ) + 1) - (1 + G1) := by ring
      have hrew : u * (((ℓ : ℝ) + 1) * Q_seq c -
          (((1 + u) / (u * ((ℓ : ℝ) + 1))) * Q_seq c + Q_seq c) * ((ℓ : ℝ) - G1)) =
          ((u + (1 + u) / ((ℓ : ℝ) + 1)) * (1 + G1) - (1 + u)) * Q_seq c := by
        rw [hlG]
        field_simp [ne_of_gt hu_pos, ne_of_gt hℓ1_pos]
        ring
      have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_left hmaster (((ℓ : ℝ) + 1) * Q_seq c))
        (le_of_lt hu_pos)
      linarith
    have hstep1 : 1 ≤ (u + (1 + u) / ((ℓ : ℝ) + 1)) * (((2 + u) / u) * (M / (M + 2))) - (1 + u) := by
      have hM2_pos : 0 < M + 2 := by positivity
      have hcore : 2 ≤ (u + 1) * (1 + (ℓ : ℝ) * u / 2) := by nlinarith
      have hmul1 : 2 * (u * ((ℓ : ℝ) + 1)) ≤ (u + 1) * M := by
        rw [hM_fac]; nlinarith
      have hkey : (2 + u) * (u * ((ℓ : ℝ) + 1) * (M + 2)) ≤
          ((u * ((ℓ : ℝ) + 1) + (1 + u)) * (2 + u)) * M := by
        nlinarith
      have hdiv_ge : 2 + u ≤ (u + (1 + u) / ((ℓ : ℝ) + 1)) * (((2 + u) / u) * (M / (M + 2))) := by
        have hdenom_pos : 0 < u * ((ℓ : ℝ) + 1) * (M + 2) := by positivity
        rw [show (u + (1 + u) / ((ℓ : ℝ) + 1)) * (((2 + u) / u) * (M / (M + 2))) =
            ((u * ((ℓ : ℝ) + 1) + (1 + u)) * (2 + u) * M) / (u * ((ℓ : ℝ) + 1) * (M + 2)) by
          field_simp [ne_of_gt hu_pos, ne_of_gt hℓ1_pos, ne_of_gt hM2_pos]]
        exact (le_div_iff₀ hdenom_pos).mpr (by linarith)
      linarith
    have hstep2 : 1 ≤ (u + (1 + u) / ((ℓ : ℝ) + 1)) * (1 + G1) - (1 + u) := by
      have hpos : 0 ≤ u + (1 + u) / ((ℓ : ℝ) + 1) := by positivity
      have := mul_le_mul_of_nonneg_left h1G1_ge hpos
      linarith
    have hfin : Q_seq c ≤ u * (((ℓ : ℝ) + 1) * Q_seq c - S_seq c ^ 2) := by
      have h1 : Q_seq c ≤ ((u + (1 + u) / ((ℓ : ℝ) + 1)) * (1 + G1) - (1 + u)) * Q_seq c := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hstep2 (le_of_lt hQpos)
      exact le_trans h1 hcomb
    have hmulQ : Q_seq c * Q_seq c ≤ Q_seq c * (u * (((ℓ : ℝ) + 1) * Q_seq c - S_seq c ^ 2)) :=
      mul_le_mul_of_nonneg_left hfin (le_of_lt hQpos)
    rw [← sq, ← mul_assoc, huQ] at hmulQ
    exact hmulQ

/-! ### The angle between the longitudinal and transverse weights -/

/-- Bound the constant component of the residual after projecting a unit vector
onto another unit vector. Both the overlap and the sums use counting measure. -/
theorem orthogonal_projection_angle {n : ℕ} (x y : Fin n → ℝ)
    (hx : Q_seq x = 1) (hy : Q_seq y = 1) :
    let p := ∑ i, x i * y i
    (S_seq y - p * S_seq x) ^ 2 ≤ (n : ℝ) * (1 - p ^ 2) := by
  dsimp only
  set p := ∑ i, x i * y i
  let r := fun i => y i - p * x i
  have hS : S_seq r = S_seq y - p * S_seq x := by
    simp [r, S_seq, Finset.sum_sub_distrib, Finset.mul_sum]
  have hQ : Q_seq r = 1 - p ^ 2 := by
    calc
      Q_seq r = ∑ i, (y i ^ 2 - (2 * p) * (x i * y i) + p ^ 2 * x i ^ 2) :=
        Finset.sum_congr rfl fun i _ => by dsimp [r]; ring
      _ = Q_seq y - (2 * p) * p + p ^ 2 * Q_seq x := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
      _ = _ := by rw [hx, hy]; ring
  simpa only [hS, hQ] using S_sq_le_mul_Q r

/-- With a trailing zero on the shorter vector, the squared normalized mean of
the longer vector can increase by at most twice the sine of the angle. -/
private lemma mean_sq_angle {ℓ : ℕ} {c : Fin ℓ → ℝ} {d : Fin (ℓ + 1) → ℝ}
    {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hu2 : u ^ 2 = Q_seq c) (hv2 : v ^ 2 = Q_seq d) (hw2 : w ^ 2 = (ℓ : ℝ) + 1)
    (hc : 0 ≤ S_seq c) (hd : 0 ≤ S_seq d) :
    let a := S_seq c / (u * w)
    let b := S_seq d / (v * w)
    let p := P_cd c d / (u * v)
    b ^ 2 ≤ a ^ 2 + 2 * Real.sqrt (1 - p ^ 2) := by
  dsimp only
  let x : Fin (ℓ + 1) → ℝ := Fin.lastCases 0 (fun i => c i / u)
  let y : Fin (ℓ + 1) → ℝ := fun i => d i / v
  have hx : Q_seq x = 1 := by
    simp only [Q_seq, x, Fin.sum_univ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_last,
      zero_pow (by decide : 2 ≠ 0), add_zero, div_pow, ← Finset.sum_div]
    exact div_eq_one_iff_eq (by positivity) |>.mpr hu2.symm
  have hy : Q_seq y = 1 := by
    simp only [Q_seq, y, div_pow, ← Finset.sum_div]
    exact div_eq_one_iff_eq (by positivity) |>.mpr hv2.symm
  have hp : ∑ i, x i * y i = P_cd c d / (u * v) := by
    rw [Fin.sum_univ_castSucc]
    simp only [x, y, Fin.lastCases_castSucc, Fin.lastCases_last, zero_mul, add_zero,
      div_mul_div_comm, ← Finset.sum_div]
    rfl
  have hxS : S_seq x = S_seq c / u := by
    simp [S_seq, x, Fin.sum_univ_castSucc, ← Finset.sum_div]
  have hyS : S_seq y = S_seq d / v := by simp [S_seq, y, ← Finset.sum_div]
  set p := P_cd c d / (u * v)
  set a := S_seq c / (u * w)
  set b := S_seq d / (v * w)
  have ha : 0 ≤ a := div_nonneg hc (by positivity)
  have hb : 0 ≤ b := div_nonneg hd (by positivity)
  have haw : a * w = S_seq x := by rw [hxS]; dsimp [a]; field_simp
  have hbw : b * w = S_seq y := by rw [hyS]; dsimp [b]; field_simp
  have hA := orthogonal_projection_angle x y hx hy
  dsimp only at hA
  rw [hp, Nat.cast_add_one, ← hw2, ← haw, ← hbw,
    show b * w - p * (a * w) = (b - p * a) * w by ring, mul_pow, mul_comm (w ^ 2)] at hA
  have hres := (le_of_mul_le_mul_right hA (sq_pos_of_pos hw))
  have hp1 : p ≤ 1 := by nlinarith only [hres, sq_nonneg (b - p * a), sq_nonneg (p - 1)]
  have hs := Real.le_sqrt_of_sq_le hres
  have hab : b - a ≤ Real.sqrt (1 - p ^ 2) := by nlinarith only [hs, mul_nonneg ha (sub_nonneg.mpr hp1)]
  have hunit (z : Fin (ℓ + 1) → ℝ) (hz : Q_seq z = 1) (t : ℝ) (ht : t * w = S_seq z) :
      t ≤ 1 := by
    have h := S_sq_le_mul_Q z
    rw [hz, mul_one, Nat.cast_add_one, ← hw2, ← ht, mul_pow] at h
    have ht2 : t ^ 2 ≤ 1 := (mul_le_mul_iff_left₀ (sq_pos_of_pos hw)).mp (by simpa using h)
    nlinarith only [ht2, sq_nonneg (t - 1)]
  have hab2 := add_le_add (hunit x hx a haw) (hunit y hy b hbw)
  calc
    b ^ 2 = a ^ 2 + (b - a) * (a + b) := by ring
    _ ≤ a ^ 2 + Real.sqrt (1 - p ^ 2) * (a + b) := by gcongr
    _ ≤ _ := by nlinarith only [mul_nonneg (Real.sqrt_nonneg (1 - p^2)) (sub_nonneg.mpr hab2)]

/-! ### Uniform finite-size lower bound -/

/-- The explicit lower bound for a box of side `ℓ`. -/
def productThresholdLowerBound (D ℓ : ℕ) : ℝ :=
  let n := (ℓ : ℝ) + 1
  (ℓ / n) * (Real.exp 1 / 2) * ((D : ℝ) / n ^ 2) *
    Real.exp (-((D - 1 : ℕ) : ℝ) * (2 * Real.sqrt (Real.exp 1 * D) / n +
      Real.exp 1 * D / n ^ 2))

/-- The one-variable exponential estimate used after normalizing the two weights.
Here `A` and `B` are their squared constant components and `δ` is the
longitudinal Dirichlet energy divided by the squared norm. -/
private lemma product_energy_estimate (m : ℕ) {A B δ n : ℝ}
    (hn : 0 < n) (hA : 0 ≤ A) (hB : 0 ≤ B) (hA1 : A ≤ 1) (hB1 : B ≤ 1)
    (hδ : 0 ≤ δ) (hSob : 1 ≤ 2 * n ^ 2 * δ * (1 - A))
    (hAngle : B ≤ A + 2 * Real.sqrt δ) :
    let D := (m : ℝ) + 1
    let C := Real.exp 1 * D / (2 * n ^ 2)
    let err := 2 * Real.sqrt (Real.exp 1 * D) / n + Real.exp 1 * D / n ^ 2
    C * Real.exp (-(m : ℝ) * err) * (A * B ^ m) ≤ δ := by
  dsimp only
  set D := (m : ℝ) + 1
  set C := Real.exp 1 * D / (2 * n ^ 2)
  set err := 2 * Real.sqrt (Real.exp 1 * D) / n + Real.exp 1 * D / n ^ 2
  have hD : 0 < D := by positivity
  have hC : 0 ≤ C := by positivity
  have herr : 0 ≤ err := by positivity
  by_cases hlarge : C ≤ δ
  · have he : Real.exp (-(m : ℝ) * err) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp) herr)
    have hprod : A * B ^ m ≤ 1 := by
      simpa using mul_le_mul hA1 (pow_le_one₀ hB hB1 (n := m)) (pow_nonneg hB _) zero_le_one
    exact (calc
      C * Real.exp (-(m : ℝ) * err) * (A * B ^ m) ≤ C * 1 * 1 := by gcongr
      _ = C := by ring).trans hlarge
  · have hδn : δ * n ^ 2 ≤ Real.exp 1 * D := by
      have h := (le_div_iff₀ (show 0 < 2 * n ^ 2 by positivity)).mp (le_of_lt (lt_of_not_ge hlarge))
      nlinarith only [h, mul_nonneg hδ (sq_nonneg n)]
    have hsqrt : Real.sqrt δ * n ≤ Real.sqrt (Real.exp 1 * D) :=
      Real.le_sqrt_of_sq_le (by rwa [mul_pow, Real.sq_sqrt hδ])
    have hB' : B ≤ A + err := by
      have hs := (le_div_iff₀ hn).mpr hsqrt
      have hnn : 0 ≤ Real.exp 1 * D / n ^ 2 := by positivity
      dsimp only [err]; rw [mul_div_assoc]; linarith
    let x := 1 - A
    have hAe : A ≤ Real.exp (-x) := by simpa [x] using Real.add_one_le_exp (-x)
    have hBe : B ≤ Real.exp (-x + err) := by
      have h := Real.add_one_le_exp (-x + err)
      dsimp [x] at h; linarith
    have hprod : A * B ^ m ≤ Real.exp (-D * x + (m : ℝ) * err) := calc
      A * B ^ m ≤ Real.exp (-x) * Real.exp (-x + err) ^ m := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; dsimp [D]; ring
    have hcore : Real.exp (1 - D * x) ≤ 2 * n ^ 2 * δ / D := by
      have ht := Real.add_one_le_exp (D * x - 1)
      have hx : D * x ≤ Real.exp (D * x - 1) := by linarith
      have ht' : 1 ≤ 2 * n ^ 2 * δ * x := hSob
      have hh := mul_le_mul_of_nonneg_right ht' hD.le
      have hg := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2 * n ^ 2 * δ by positivity)
      rw [show 1 - D * x = -(D * x - 1) by ring, Real.exp_neg,
        ← one_div, div_le_div_iff₀ (Real.exp_pos _) hD]
      nlinarith only [hh, hg]
    calc
      C * Real.exp (-(m : ℝ) * err) * (A * B ^ m)
          ≤ C * Real.exp (-(m : ℝ) * err) * Real.exp (-D * x + (m : ℝ) * err) := by gcongr
      _ = Real.exp (1 - D * x) * D / (2 * n ^ 2) := by
        dsimp only [C]
        rw [show Real.exp 1 * D / (2 * n ^ 2) * Real.exp (-(m : ℝ) * err) *
            Real.exp (-D * x + (m : ℝ) * err) =
            (Real.exp 1 * Real.exp (-(m : ℝ) * err) * Real.exp (-D * x + (m : ℝ) * err)) *
            D / (2 * n ^ 2) by ring, ← Real.exp_add, ← Real.exp_add]
        congr 3
        ring
      _ ≤ δ := by
        rw [div_le_iff₀ (by positivity)]
        have h := (le_div_iff₀ hD).mp hcore
        linarith

/-- Write the numerator and denominator in terms of the normalized means and
the longitudinal energy. The coefficient condition only enters through the
angle estimate and the lower bound on the numerator. -/
private theorem normalized_product_estimates {D ℓ : ℕ} (hD : 2 ≤ D) (hℓ : 1 ≤ ℓ)
    {c : Fin ℓ → ℝ} {d : Fin (ℓ + 1) → ℝ} (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i)
    (hK : K1 D c d ≤ K3 D c d) :
    let n := (ℓ : ℝ) + 1
    let A := S_seq c ^ 2 / (Q_seq c * n)
    let B := S_seq d ^ 2 / (Q_seq d * n)
    let δ := (Q_seq c - A_seq c) / Q_seq c
    0 < A ∧ 0 < B ∧ A ≤ 1 ∧ B ≤ 1 ∧ 0 ≤ δ ∧
      1 ≤ 2 * n ^ 2 * δ * (1 - A) ∧ B ≤ A + 2 * Real.sqrt δ ∧
      (ℓ / n) * δ ≤ gapThreshold D c d * (A * B ^ (D - 1)) := by
  dsimp only
  set n := (ℓ : ℝ) + 1
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hn : 0 < n := by positivity
  have hQc := Q_pos_of_pos hℓ hc
  have hQd := Q_pos_of_pos (Nat.succ_pos _) hd
  have hSc := S_pos_of_pos hℓ hc
  have hSd := S_pos_of_pos (Nat.succ_pos _) hd
  set A := S_seq c ^ 2 / (Q_seq c * n)
  set B := S_seq d ^ 2 / (Q_seq d * n)
  set δ := (Q_seq c - A_seq c) / Q_seq c
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  refine ⟨hA, hB, ?_, ?_, div_nonneg (Q_sub_A_nonneg c) hQc.le, ?_, ?_, ?_⟩
  · apply (div_le_one (by positivity)).mpr
    have h := S_sq_le_mul_Q c
    dsimp [n]; nlinarith only [h, hQc]
  · apply (div_le_one (by positivity)).mpr
    simpa [n, mul_comm] using S_sq_le_mul_Q d
  · have h := discrete_sobolev_variance hℓ c
    change Q_seq c ^ 2 ≤ 2 * n * (Q_seq c - A_seq c) * (n * Q_seq c - S_seq c ^ 2) at h
    dsimp only [δ, A]
    field_simp
    nlinarith only [h]
  · have hpow : D - 1 = (D - 2) + 1 := by omega
    unfold K1 K3 at hK
    rw [hpow, pow_succ, ← mul_assoc, mul_right_comm (A_seq c)] at hK
    have hP := le_of_mul_le_mul_right hK (pow_pos hQd _)
    let u := Real.sqrt (Q_seq c)
    let v := Real.sqrt (Q_seq d)
    let w := Real.sqrt n
    have hu : 0 < u := Real.sqrt_pos.2 hQc
    have hv : 0 < v := Real.sqrt_pos.2 hQd
    have hw : 0 < w := Real.sqrt_pos.2 hn
    have hu2 : u ^ 2 = Q_seq c := Real.sq_sqrt hQc.le
    have hv2 : v ^ 2 = Q_seq d := Real.sq_sqrt hQd.le
    have hw2 : w ^ 2 = n := Real.sq_sqrt hn.le
    have hang := mean_sq_angle hu hv hw hu2 hv2 hw2 hSc.le hSd.le
    dsimp only at hang
    simp only [div_pow, mul_pow, hu2, hv2, hw2] at hang
    have hsin : 1 - P_cd c d ^ 2 / (Q_seq c * Q_seq d) ≤ δ := by
      dsimp only [δ]
      field_simp
      linarith only [hP]
    exact hang.trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hsin) (by norm_num : (0 : ℝ) ≤ 2)) _)
  · have hK4 : 0 < K4 D c d := by unfold K4; positivity
    have hK0 : 0 < K0 D c d := by unfold K0; positivity
    have hK4eq : K4 D c d * ((ℓ : ℝ) / n) = K0 D c d * (A * B ^ (D - 1)) := by
      unfold K4 K0
      change _ / ((ℓ : ℝ) * n ^ _) * _ = _
      dsimp only [A, B]
      rw [pow_mul]
      simp only [div_pow, mul_pow]
      field_simp
    have hene : δ * K0 D c d = K0 D c d - K1 D c d := by
      unfold K0 K1
      dsimp only [δ]
      field_simp
    have hnum : δ * K0 D c d ≤ K0 D c d + K3 D c d - 2 * K1 D c d := by
      rw [hene]; linarith
    have hgap : δ * K0 D c d ≤ gapThreshold D c d * K4 D c d := by
      simpa only [gapThreshold, div_mul_cancel₀ _ hK4.ne'] using hnum
    apply le_of_mul_le_mul_right (a := K0 D c d) _ hK0
    calc
      ℓ / n * δ * K0 D c d = (δ * K0 D c d) * (ℓ / n) := by ring
      _ ≤ (gapThreshold D c d * K4 D c d) * (ℓ / n) := by gcongr
      _ = _ := by rw [mul_assoc, hK4eq]; ring

/-- **Theorem 3B.** Uniform finite-box lower bound for all positive product
weights satisfying `K₃ ≥ K₁`, in every dimension `D ≥ 2`. -/
theorem product_threshold_lower_bound {D ℓ : ℕ} (hD : 2 ≤ D) (hℓ : 1 ≤ ℓ)
    {c : Fin ℓ → ℝ} {d : Fin (ℓ + 1) → ℝ} (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i)
    (hK : K1 D c d ≤ K3 D c d) :
    productThresholdLowerBound D ℓ ≤ gapThreshold D c d := by
  obtain ⟨hA, hB, hA1, hB1, hδ, hSob, hAngle, hgap⟩ :=
    normalized_product_estimates hD hℓ hc hd hK
  let m := D - 1
  have hm : (m : ℝ) + 1 = D := by exact_mod_cast (show m + 1 = D by dsimp [m]; omega)
  have he := product_energy_estimate m (by positivity) hA.le hB.le hA1 hB1 hδ hSob hAngle
  dsimp only at he
  rw [hm] at he
  have hl : 0 ≤ (ℓ : ℝ) / (ℓ + 1) := by positivity
  apply le_of_mul_le_mul_right _ (mul_pos hA (pow_pos hB m))
  calc
    _ = ((ℓ : ℝ) / (ℓ + 1)) * (_ * _ * _) := by unfold productThresholdLowerBound; dsimp [m]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left he hl).trans hgap

/-! ### Lower limit after optimizing over all admissible weights -/

open Filter Topology

/-- Infimum of the scaled thresholds at a fixed box size. Extended reals
also cover an empty admissible class and divergent lower limits. -/
def optimalScaledProductThreshold (D ℓ : ℕ) : EReal :=
  sInf {z | ∃ (c : Fin ℓ → ℝ) (d : Fin (ℓ + 1) → ℝ),
    (∀ i, 0 < c i) ∧ (∀ i, 0 < d i) ∧ K1 D c d ≤ K3 D c d ∧
      z = (((ℓ : ℝ) ^ 2 * gapThreshold D c d : ℝ) : EReal)}

/-- Constant unit weights give an admissible pair at every positive side length. -/
theorem optimalScaledProductThreshold_lt_top {D ℓ : ℕ} (hD : 2 ≤ D) (hℓ : 1 ≤ ℓ) :
    optimalScaledProductThreshold D ℓ < ⊤ := by
  let c : Fin ℓ → ℝ := fun _ => 1
  let d : Fin (ℓ + 1) → ℝ := fun _ => 1
  have hK : K1 D c d ≤ K3 D c d := by
    simp only [K1, K3, A_seq, Q_seq, P_cd, c, d, one_pow, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add_one]
    rw [show D - 1 = D - 2 + 1 by omega, pow_succ, ← mul_assoc, mul_right_comm,
      Nat.cast_sub hℓ, Nat.cast_one]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  apply lt_of_le_of_lt (b := (((ℓ : ℝ) ^ 2 * gapThreshold D c d : ℝ) : EReal)) _ (EReal.coe_lt_top _)
  exact sInf_le ⟨c, d, fun _ => zero_lt_one, fun _ => zero_lt_one, hK, rfl⟩

/-- Multiplication by the squared side length cancels the leading power in the
finite-box estimate. The exponential boundary correction tends to one. -/
theorem tendsto_scaled_productThresholdLowerBound (D : ℕ) :
    Tendsto (fun ℓ : ℕ => (ℓ : ℝ) ^ 2 * productThresholdLowerBound D ℓ) atTop
      (𝓝 (Real.exp 1 / 2 * D)) := by
  let q := fun ℓ : ℕ => 1 / ((ℓ : ℝ) + 1)
  let r := fun ℓ : ℕ => (ℓ : ℝ) / (ℓ + 1)
  have hq : Tendsto q atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hr : Tendsto r atTop (𝓝 1) := tendsto_natCast_div_add_atTop (1 : ℝ)
  have herror := ((hq.const_mul (2 * Real.sqrt (Real.exp 1 * D))).add
    ((hq.pow 2).const_mul (Real.exp 1 * D))).const_mul (-((D - 1 : ℕ) : ℝ))
  have h := (((hr.pow 3).mul_const (Real.exp 1 / 2 * D)).mul (Real.continuous_exp.continuousAt.tendsto.comp herror))
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, Real.exp_zero,
    one_pow, one_mul, mul_one] at h
  refine h.congr fun ℓ => ?_
  dsimp [q, r, productThresholdLowerBound]
  simp only [div_eq_mul_inv, ← inv_pow, one_mul]
  ring

/-- Pass a uniform finite-box estimate through the infimum and then the lower limit. -/
private lemma le_liminf_optimalScaled_of_bound {D : ℕ} {f : ℕ → ℝ} {C : ℝ}
    (hlim : Tendsto f atTop (𝓝 C))
    (hb : ∀ ℓ, 1 ≤ ℓ → ∀ (c : Fin ℓ → ℝ) (d : Fin (ℓ + 1) → ℝ),
      (∀ i, 0 < c i) → (∀ i, 0 < d i) → K1 D c d ≤ K3 D c d →
        f ℓ ≤ (ℓ : ℝ) ^ 2 * gapThreshold D c d) :
    (C : EReal) ≤ liminf (optimalScaledProductThreshold D) atTop := by
  have hcoe : Tendsto (fun ℓ => (f ℓ : EReal)) atTop (𝓝 (C : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hlim
  rw [← hcoe.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  apply le_sInf
  rintro z ⟨c, d, hc, hd, hK, rfl⟩
  exact_mod_cast hb ℓ hℓ c d hc hd hK

/-- **Theorem 3B, asymptotic form.** First minimize over each box's positive
admissible weights, then take the lower limit in side length at fixed dimension. -/
theorem product_threshold_liminf_lower_bound {D : ℕ} (hD : 2 ≤ D) :
    ((Real.exp 1 / 2 * D : ℝ) : EReal) ≤ liminf (optimalScaledProductThreshold D) atTop := by
  apply le_liminf_optimalScaled_of_bound (tendsto_scaled_productThresholdLowerBound D)
  intro ℓ hℓ c d hc hd hK
  exact mul_le_mul_of_nonneg_left (product_threshold_lower_bound hD hℓ hc hd hK) (sq_nonneg _)

/-- No single finite coefficient bounds the optimal scaled thresholds in every dimension. -/
theorem no_dimension_independent_product_bound (C : ℝ) :
    ∃ D : ℕ, 2 ≤ D ∧ (C : EReal) < liminf (optimalScaledProductThreshold D) atTop := by
  obtain ⟨m, hm⟩ := exists_nat_gt (C / (Real.exp 1 / 2))
  refine ⟨m + 2, by omega, lt_of_lt_of_le ?_ (product_threshold_liminf_lower_bound (by omega))⟩
  apply EReal.coe_lt_coe_iff.mpr
  have h := (div_lt_iff₀ (show 0 < Real.exp 1 / 2 by positivity)).mp hm
  push_cast
  linarith [Real.exp_pos 1]

/-! ### A stronger lower bound at fixed dimension -/

/-- Coefficient obtained by keeping the power of the squared mean when optimizing
the Sobolev estimate. This is a lower bound on the optimum at fixed dimension. -/
def productDimensionLowerCoeff (D : ℕ) : ℝ :=
  (D : ℝ) / (2 * ((D : ℝ) / (D + 1)) ^ (D + 1))

/-- A weighted arithmetic–geometric mean inequality with multiplicities one and `D`. -/
private lemma product_le_mean_pow (D : ℕ) {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 < z)
    (hsum : x + D * y = ((D : ℝ) + 1) * z) :
    x * y ^ D ≤ z ^ (D + 1) := by
  have ht (v : ℝ) : v ≤ z * Real.exp (v / z - 1) := by
    have h := Real.add_one_le_exp (v / z - 1)
    rw [sub_add_cancel] at h
    simpa [mul_comm] using (div_le_iff₀ hz).mp h
  have hzero : x / z - 1 + (D : ℝ) * (y / z - 1) = 0 := by
    field_simp
    linarith only [hsum]
  calc
    x * y ^ D ≤ (z * Real.exp (x / z - 1)) * (z * Real.exp (y / z - 1)) ^ D :=
      mul_le_mul (ht x) (pow_le_pow_left₀ hy (ht y) D) (pow_nonneg hy _) (by positivity)
    _ = z ^ (D + 1) * Real.exp (x / z - 1 + (D : ℝ) * (y / z - 1)) := by
      rw [Real.exp_add, Real.exp_nat_mul, mul_pow, pow_succ]; ring
    _ = _ := by rw [hzero, Real.exp_zero, mul_one]

/-- Finite-box version of the fixed-dimensional improvement. -/
private lemma product_threshold_fixed_dim {D ℓ : ℕ} (hD : 2 ≤ D) (hℓ : 1 ≤ ℓ)
    {c : Fin ℓ → ℝ} {d : Fin (ℓ + 1) → ℝ} (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i)
    (hK : K1 D c d ≤ K3 D c d) :
    let n := (ℓ : ℝ) + 1
    let C := productDimensionLowerCoeff D
    (ℓ / n) * (C / n ^ 2) / (1 + 2 * Real.sqrt C / n) ^ (D + 1) ≤ gapThreshold D c d := by
  dsimp only
  set n := (ℓ : ℝ) + 1
  set C := productDimensionLowerCoeff D
  set η := 2 * Real.sqrt C / n
  set A := S_seq c ^ 2 / (Q_seq c * n)
  set B := S_seq d ^ 2 / (Q_seq d * n)
  set δ := (Q_seq c - A_seq c) / Q_seq c
  obtain ⟨hA, hB, hA1, hB1, hδ, hSob, hAngle, hgap⟩ :=
    normalized_product_estimates hD hℓ hc hd hK
  change B ≤ A + 2 * Real.sqrt δ at hAngle
  change 1 ≤ 2 * n ^ 2 * δ * (1 - A) at hSob
  set P := A * B ^ (D - 1)
  have hP : 0 < P := mul_pos hA (pow_pos hB _)
  have hP1 : P ≤ 1 := by
    simpa using mul_le_mul hA1 (pow_le_one₀ hB.le hB1 (n := D - 1))
      (pow_nonneg hB.le _) zero_le_one
  have hn : 0 < n := by positivity
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  set k := (D : ℝ) / (D + 1)
  have hk : 0 < k := by positivity
  have hC : 0 < C := div_pos hD0 (mul_pos (by norm_num) (pow_pos hk _))
  have hCeq : 2 * C * k ^ (D + 1) = D := by
    change 2 * ((D : ℝ) / (2 * k ^ (D + 1))) * k ^ (D + 1) = D
    field_simp
  have hη : 0 ≤ η := by positivity
  have hη1 : 1 ≤ (1 + η) ^ (D + 1) := one_le_pow₀ (by linarith)
  have hscaled : C * P ≤ (n ^ 2 * δ) * (1 + η) ^ (D + 1) := by
    by_cases hlarge : C ≤ n ^ 2 * δ
    · simpa using mul_le_mul hlarge (hP1.trans hη1) hP.le (mul_nonneg (sq_nonneg _) hδ)
    · have hsq : Real.sqrt δ * n ≤ Real.sqrt C :=
        Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt hδ, mul_comm]; exact (lt_of_not_ge hlarge).le)
      have hBe : B ≤ A + η := by
        have h := (le_div_iff₀ hn).mpr hsq
        dsimp only [η]; rw [mul_div_assoc]; linarith
      have hD1 : D - 1 + 1 = D := by omega
      have hPpow : P ≤ (A + η) ^ D := calc
        P ≤ (A + η) * (A + η) ^ (D - 1) := by
          dsimp only [P]; exact mul_le_mul (by linarith) (pow_le_pow_left₀ hB.le hBe _)
            (pow_nonneg hB.le _) (by positivity)
        _ = _ := by rw [← pow_succ', hD1]
      have hsum : (D : ℝ) * (1 - A) + D * (A + η) = (D + 1 : ℝ) * (k * (1 + η)) := by
        dsimp only [k]; field_simp; ring
      have hmean := product_le_mean_pow D (by positivity : 0 ≤ A + η)
        (by positivity : 0 < k * (1 + η)) hsum
      rw [mul_pow] at hmean
      have hmax : (D : ℝ) * (1 - A) * P ≤ k ^ (D + 1) * (1 + η) ^ (D + 1) :=
        (mul_le_mul_of_nonneg_left hPpow (mul_nonneg hD0.le (sub_nonneg.mpr hA1))).trans hmean
      have h1 := mul_le_mul_of_nonneg_right hSob (show 0 ≤ D * P from mul_nonneg hD0.le hP.le)
      have h2 := mul_le_mul_of_nonneg_left hmax (show 0 ≤ 2 * n ^ 2 * δ by positivity)
      have h3 : (D : ℝ) * P ≤ 2 * n ^ 2 * δ * (k ^ (D + 1) * (1 + η) ^ (D + 1)) := by
        linarith only [h1, h2]
      rw [← hCeq] at h3
      apply le_of_mul_le_mul_right (a := 2 * k ^ (D + 1)) _ (by positivity)
      linarith only [h3]
  apply le_of_mul_le_mul_right (a := P) _ hP
  refine le_trans ?_ hgap
  rw [show ℓ / n * (C / n ^ 2) / (1 + η) ^ (D + 1) * P =
        ℓ / n * ((C * P) / (n ^ 2 * (1 + η) ^ (D + 1))) by rw [div_mul_eq_div_div]; ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hscaled]

/-- Keeping the exact product of normalized means improves the fixed-dimensional
coefficient to `(D+1)^(D+1)/(2 D^D)`. -/
theorem product_threshold_liminf_fixed_dimension {D : ℕ} (hD : 2 ≤ D) :
    (productDimensionLowerCoeff D : EReal) ≤ liminf (optimalScaledProductThreshold D) atTop := by
  set C := productDimensionLowerCoeff D
  let f := fun ℓ : ℕ => ((ℓ : ℝ) / (ℓ + 1)) ^ 3 * C /
    (1 + 2 * Real.sqrt C * (1 / ((ℓ : ℝ) + 1))) ^ (D + 1)
  have hq := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hr := tendsto_natCast_div_add_atTop (1 : ℝ)
  have hf : Tendsto f atTop (𝓝 C) := by
    simpa [f, Pi.div_def] using (((hr.pow 3).mul_const C).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add (hq.const_mul (2 * Real.sqrt C)) |>.pow (D + 1))
      (by simp))
  apply le_liminf_optimalScaled_of_bound hf
  intro ℓ hℓ c d hc hd hK
  have h := mul_le_mul_of_nonneg_left (product_threshold_fixed_dim hD hℓ hc hd hK)
    (sq_nonneg (ℓ : ℝ))
  refine le_trans (le_of_eq ?_) h
  dsimp only [f, C]
  simp only [div_eq_mul_inv, ← inv_pow, one_mul]
  ring

end
end SpectralGapDiscovery
