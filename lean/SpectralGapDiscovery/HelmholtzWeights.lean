import SpectralGapDiscovery.Autocorrelation
import SpectralGapDiscovery.SobolevVariance
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic

/-!
# Discrete Helmholtz weights

The zero-boundary solution already used in the Sobolev proof gives a positive,
symmetric unimodal longitudinal weight on each nonempty box. The Helmholtz
equation recovers its Dirichlet energy from its first two moments. The shifted
midpoint transverse weight saturates one of the two overlap constraints.
Theorem 2A gives explicit bounds on the threshold and the gap prefactor.
-/

namespace SpectralGapDiscovery

/-- Factorization into the two boundary factors. -/
theorem uHelm_factored {ℓ : ℕ} {r : ℝ} (hr : 0 < r) (i : Fin ℓ) :
    uHelm ℓ r i = (r / (1 - r) ^ 2) *
      ((1 - r ^ (i.val + 1)) * (1 - r ^ (ℓ - i.val)) / (1 + r ^ (ℓ + 1))) := by
  unfold uHelm
  congr 1
  have hpow : r ^ (ℓ + 1) = r ^ (i.val + 1) * r ^ (ℓ - i.val) := by
    rw [← pow_add]; congr 1; omega
  field_simp [show 1 + r ^ (ℓ + 1) ≠ 0 by positivity]
  rw [hpow]; ring

/-- A solution with `0 < r < 1` has strictly positive interior weights. -/
theorem uHelm_pos {ℓ : ℕ} {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (i : Fin ℓ) :
    0 < uHelm ℓ r i := by
  rw [uHelm_factored hr]
  have h1 := sub_pos.mpr (pow_lt_one₀ hr.le hr1 (Nat.succ_ne_zero i.val))
  have h2 := sub_pos.mpr (pow_lt_one₀ hr.le hr1 (show ℓ - i.val ≠ 0 by omega))
  have h3 := sub_pos.mpr hr1
  positivity

/-- The longitudinal Helmholtz weight satisfies the hypotheses of the correlation
theorems for every length, including the two central sites of an even box. -/
theorem uHelm_posSymmUnimodal (ℓ : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    PosSymmUnimodal ℓ (uHelm ℓ r) where
  nonneg i := (uHelm_pos hr hr1 i).le
  pos i := uHelm_pos hr hr1 i
  symm i := by
    simp only [uHelm]
    rw [show ℓ - 1 - i.val + 1 = ℓ - i.val by omega,
      show ℓ - (ℓ - 1 - i.val) = i.val + 1 by omega, add_comm (r ^ (ℓ - i.val))]
  mono i j hij hj := by
    have hnear : r ^ (ℓ - j.val) ≤ r ^ (i.val + 1) :=
      pow_le_pow_of_le_one hr.le hr1.le (by omega)
    have hshift : r ^ (j.val - i.val) ≤ 1 := pow_le_one₀ hr.le hr1.le
    have hjpow : r ^ (j.val + 1) = r ^ (i.val + 1) * r ^ (j.val - i.val) := by
      rw [← pow_add]; congr 1; omega
    have hipow : r ^ (ℓ - i.val) = r ^ (ℓ - j.val) * r ^ (j.val - i.val) := by
      rw [← pow_add]; congr 1; omega
    have hpair : r ^ (j.val + 1) + r ^ (ℓ - j.val) ≤ r ^ (i.val + 1) + r ^ (ℓ - i.val) := by
      rw [hjpow, hipow]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hnear) (sub_nonneg.mpr hshift)]
    unfold uHelm
    gcongr

/-- First-moment identity for the longitudinal Dirichlet energy. -/
theorem uHelm_energy_identity (ℓ : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    2 * (Q_seq (uHelm ℓ r) - A_seq (uHelm ℓ r)) +
      (1 - r) ^ 2 / r * Q_seq (uHelm ℓ r) = S_seq (uHelm ℓ r) := by
  rw [← dirichletBilin_self, dirichletBilin_eq_laplacian]
  unfold Q_seq S_seq
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrArg ((uHelm ℓ r i) * ·) (uHelm_helmholtz hr hr1 i)
  linarith only [h]

/-- The dimension-dependent powers cancel from both admissibility tests. -/
theorem product_coefficients_admissible_iff {D ℓ : ℕ} (hD : 2 ≤ D)
    (c : Fin ℓ → ℝ) (d : Fin (ℓ + 1) → ℝ) (hd : 0 < Q_seq d) :
    max (K1 D c d) (K2 D c d) ≤ K3 D c d ↔
      max (A_seq c * Q_seq d) (Q_seq c * A_seq d) ≤ P_cd c d ^ 2 := by
  have hpow : D - 1 = D - 2 + 1 := by omega
  unfold K1 K2 K3
  rw [hpow, pow_succ, ← mul_assoc, mul_right_comm (A_seq c), ← max_mul_of_nonneg _ _ (pow_nonneg hd.le _)]
  exact mul_le_mul_iff_left₀ (pow_pos hd _)


noncomputable section
open Finset BigOperators

/-- Dimensionless longitudinal profile with zero boundary values. -/
def helmholtzWeight (ℓ : ℕ) (r : ℝ) (i : Fin ℓ) : ℝ :=
  1 - (r ^ (i.val + 1) + r ^ (ℓ - i.val)) / (1 + r ^ (ℓ + 1))

theorem helmholtzWeight_posSymmUnimodal (ℓ : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    PosSymmUnimodal ℓ (helmholtzWeight ℓ r) := by
  have h := uHelm_posSymmUnimodal ℓ hr hr1
  have hs : 0 < r / (1 - r) ^ 2 := by have := sub_pos.mpr hr1; positivity
  have heq (i : Fin ℓ) : uHelm ℓ r i = r / (1 - r) ^ 2 * helmholtzWeight ℓ r i := rfl
  have hpos i : 0 < helmholtzWeight ℓ r i := pos_of_mul_pos_right (heq i ▸ h.pos i) hs.le
  refine ⟨⟨fun i => (hpos i).le, ?_, ?_⟩, hpos⟩
  · intro i
    exact mul_left_cancel₀ hs.ne' (show _ = _ from h.symm i)
  · intro i j hij hj
    exact le_of_mul_le_mul_left (show _ ≤ _ from h.mono i j hij hj) hs

/-- The transverse profile averages the two adjacent longitudinal weights and
then translates all entries by the same amount. -/
def transverseWeight {ℓ : ℕ} (c : Fin ℓ → ℝ) (β : ℝ) (i : Fin (ℓ + 1)) : ℝ :=
  (cPad c i.val + cPad c (i.val + 1)) / 2 + β

private lemma cPad_reflect {ℓ : ℕ} {c : Fin ℓ → ℝ} (hc : SymmUnimodal ℓ c)
    {k : ℕ} (hk : k ≤ ℓ + 1) : cPad c (ℓ + 1 - k) = cPad c k := by
  by_cases h0 : k = 0
  · subst k; simp [cPad_last, cPad_zero]
  by_cases he : k = ℓ + 1
  · subst k; simp [cPad_last, cPad_zero]
  have h : 1 ≤ k ∧ k ≤ ℓ := by omega
  have h' : 1 ≤ ℓ + 1 - k ∧ ℓ + 1 - k ≤ ℓ := by omega
  unfold cPad
  rw [dite_eq_left_of_eq_true (eq_true h'), dite_eq_left_of_eq_true (eq_true h), ← hc.symm ⟨k - 1, by omega⟩]
  congr 1
  apply Fin.ext
  dsimp; omega

private lemma cPad_mono_half {ℓ : ℕ} {c : Fin ℓ → ℝ} (hc : SymmUnimodal ℓ c)
    {k j : ℕ} (hkj : k ≤ j) (hj : 2 * j ≤ ℓ + 1) : cPad c k ≤ cPad c j := by
  by_cases h0 : k = 0
  · subst k; rw [cPad_zero]; unfold cPad; split <;> simp [hc.nonneg]
  have hk : 1 ≤ k ∧ k ≤ ℓ := by omega
  have hj' : 1 ≤ j ∧ j ≤ ℓ := by omega
  simp only [cPad, hk, hj']
  apply hc.mono <;> dsimp <;> omega

theorem transverseWeight_posSymmUnimodal {ℓ : ℕ} (hℓ : 0 < ℓ) {c : Fin ℓ → ℝ}
    (hc : PosSymmUnimodal ℓ c) {β : ℝ} (hβ : 0 ≤ β) :
    PosSymmUnimodal (ℓ + 1) (transverseWeight c β) := by
  have hp (i : Fin (ℓ + 1)) : 0 < transverseWeight c β i := by
    unfold transverseWeight
    by_cases hi : i.val < ℓ
    · rw [show cPad c (i.val + 1) = c ⟨i.val, hi⟩ from cPad_succ c ⟨i.val, hi⟩]
      have hn : 0 ≤ cPad c i.val := by unfold cPad; split <;> simp [hc.nonneg]
      linarith [hc.pos ⟨i.val, hi⟩]
    · have he : i.val = ℓ := by omega
      rw [he, cPad_last]
      have hx := cPad_succ c ⟨ℓ - 1, by omega⟩
      dsimp only at hx
      rw [show ℓ - 1 + 1 = ℓ by omega] at hx
      rw [hx]; linarith [hc.pos ⟨ℓ - 1, by omega⟩]
  refine ⟨⟨fun i => (hp i).le, ?_, ?_⟩, hp⟩
  · intro i
    dsimp only [transverseWeight]
    rw [show ℓ + 1 - 1 - i.val = ℓ + 1 - (i.val + 1) by omega,
      show ℓ + 1 - (i.val + 1) + 1 = ℓ + 1 - i.val by omega,
      cPad_reflect hc.toSymmUnimodal (by omega), cPad_reflect hc.toSymmUnimodal (by omega)]
    ring
  · intro i j hij hj
    by_cases he : i = j
    · subst j; rfl
    have hij' : i.val < j.val := lt_of_le_of_ne hij (fun h => he (Fin.ext h))
    have h1 := cPad_mono_half hc.toSymmUnimodal hij (by omega)
    have h2 : cPad c (i.val + 1) ≤ cPad c (j.val + 1) := by
      by_cases hh : 2 * (j.val + 1) ≤ ℓ + 1
      · exact cPad_mono_half hc.toSymmUnimodal (by omega) hh
      · rw [show j.val + 1 = ℓ + 1 - j.val by omega, cPad_reflect hc.toSymmUnimodal (by omega)]
        exact cPad_mono_half hc.toSymmUnimodal (by omega) (by omega)
    dsimp only [transverseWeight]; linarith

private lemma sum_cPad_apply {ℓ : ℕ} (c : Fin ℓ → ℝ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ i : Fin (ℓ + 1), f (cPad c i.val)) = ∑ i, f (c i) ∧
    (∑ i : Fin (ℓ + 1), f (cPad c (i.val + 1))) = ∑ i, f (c i) := by
  constructor
  · rw [Fin.sum_univ_succ]; simp [Fin.val_succ, cPad_succ, cPad_zero, hf]
  · rw [Fin.sum_univ_castSucc]; simp [cPad_succ, cPad_last, hf]

private lemma sum_cPad_adjacent {ℓ : ℕ} (c : Fin ℓ → ℝ) :
    (∑ i : Fin (ℓ + 1), cPad c i.val * cPad c (i.val + 1)) = A_seq c := by
  rw [Fin.sum_univ_castSucc]; simp only [Fin.val_last, cPad_last, mul_zero, add_zero,
    Fin.val_castSucc, cPad_succ]
  cases ℓ with
  | zero => simp [A_seq]
  | succ n =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, cPad_zero, zero_mul, zero_add, Fin.val_succ]
    exact Finset.sum_congr rfl fun i _ => congrArg (· * c i.succ) (cPad_succ c i.castSucc)

/-- Overlap at zero shift, before adding the uniform translation. -/
def midpointOverlap {ℓ : ℕ} (c : Fin ℓ → ℝ) : ℝ := (Q_seq c + A_seq c) / 2

theorem transverseWeight_sum {ℓ : ℕ} (c : Fin ℓ → ℝ) (β : ℝ) :
    S_seq (transverseWeight c β) = S_seq c + ((ℓ : ℝ) + 1) * β := by
  have ⟨h1, h2⟩ := sum_cPad_apply c id rfl
  simp only [id_eq] at h1 h2
  simp [transverseWeight, S_seq, Finset.sum_add_distrib, ← Finset.sum_div, h1, h2]

theorem transverseWeight_overlap {ℓ : ℕ} (c : Fin ℓ → ℝ) (β : ℝ) :
    P_cd c (transverseWeight c β) = midpointOverlap c + S_seq c * β := by
  have h := sum_cPad_adjacent c
  rw [Fin.sum_univ_castSucc] at h
  simp only [Fin.val_last, cPad_last, mul_zero, add_zero, Fin.val_castSucc, cPad_succ] at h
  unfold P_cd transverseWeight midpointOverlap Q_seq S_seq
  simp only [cPad_succ]
  calc
    _ = ∑ i, (cPad c i.val * c i / 2 + c i ^ 2 / 2 + c i * β) :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
                    ← Finset.sum_div, ← Finset.sum_div, h]; ring

theorem transverseWeight_sq_sum {ℓ : ℕ} (c : Fin ℓ → ℝ) (β : ℝ) :
    Q_seq (transverseWeight c β) =
      midpointOverlap c + 2 * S_seq c * β + ((ℓ : ℝ) + 1) * β ^ 2 := by
  have ⟨h1, h2⟩ := sum_cPad_apply c (fun x => x ^ 2) (by norm_num)
  have ⟨hs1, hs2⟩ := sum_cPad_apply c id rfl
  simp only [id_eq] at hs1 hs2
  calc
    _ = ∑ i : Fin (ℓ + 1), (cPad c i.val ^ 2 / 4 + cPad c (i.val + 1) ^ 2 / 4 +
          cPad c i.val * cPad c (i.val + 1) / 2 + cPad c i.val * β +
          cPad c (i.val + 1) * β + β ^ 2) :=
      Finset.sum_congr rfl fun i _ => by unfold transverseWeight; ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, h1, h2, hs1, hs2,
        sum_cPad_adjacent, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add_one, midpointOverlap, S_seq, Q_seq]
      ring

/-- The sum of the two endpoints of the untranslated midpoint profile. -/
def midpointEnds {ℓ : ℕ} (c : Fin ℓ → ℝ) : ℝ :=
  transverseWeight c 0 0 + transverseWeight c 0 (Fin.last ℓ)

theorem transverseWeight_adjacent {ℓ : ℕ} (c : Fin ℓ → ℝ) (β : ℝ) :
    A_seq (transverseWeight c β) = A_seq (transverseWeight c 0) +
      (2 * S_seq c - midpointEnds c) * β + (ℓ : ℝ) * β ^ 2 := by
  let y := transverseWeight c 0
  have hy : S_seq y = S_seq c := by simp [y, transverseWeight_sum]
  have hleft := Fin.sum_univ_castSucc y
  have hright := Fin.sum_univ_succ y
  have hs : (∑ i : Fin ℓ, y i.castSucc) + (∑ i : Fin ℓ, y i.succ) =
      2 * S_seq c - midpointEnds c := by
    change _ = 2 * S_seq c - (y 0 + y (Fin.last ℓ))
    change (∑ i, y i) = S_seq c at hy
    linarith only [hy, hleft, hright]
  have hd (i) : transverseWeight c β i = y i + β := by simp [y, transverseWeight]
  change (∑ i : Fin ℓ, transverseWeight c β i.castSucc * transverseWeight c β i.succ) = _
  simp_rw [hd]
  calc
    _ = ∑ i : Fin ℓ, (y i.castSucc * y i.succ + (y i.castSucc + y i.succ) * β + β ^ 2) :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
        hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl

/-- A scalar quadratic describing the amount by which an overlap constraint
fails at a chosen translation. -/
structure ShiftQuadratic where
  a : ℝ
  b : ℝ
  c : ℝ

def ShiftQuadratic.eval (q : ShiftQuadratic) (β : ℝ) : ℝ := q.a * β ^ 2 + q.b * β + q.c

def ShiftQuadratic.upperRoot (q : ShiftQuadratic) : ℝ :=
  (-q.b + Real.sqrt (q.b ^ 2 - 4 * q.a * q.c)) / (2 * q.a)

/-- An upward-opening quadratic negative at zero has a positive upper root.
Its nonnegative feasible translations form exactly the interval ending there. -/
theorem ShiftQuadratic.upperRoot_spec (q : ShiftQuadratic) (ha : 0 < q.a) (hc : q.c < 0) :
    0 < q.upperRoot ∧ q.eval q.upperRoot = 0 ∧
      ∀ x, 0 ≤ x → (q.eval x ≤ 0 ↔ x ≤ q.upperRoot) := by
  let s := Real.sqrt (q.b ^ 2 - 4 * q.a * q.c)
  have hdisc : q.b ^ 2 < q.b ^ 2 - 4 * q.a * q.c := by nlinarith [mul_neg_of_pos_of_neg ha hc]
  have hs : s ^ 2 = q.b ^ 2 - 4 * q.a * q.c := Real.sq_sqrt ((sq_nonneg _).trans hdisc.le)
  have hbig : |q.b| < s := (Real.lt_sqrt (abs_nonneg _)).mpr (by simpa using hdisc)
  have hp : 0 < s - q.b := sub_pos.mpr ((le_abs_self _).trans_lt hbig)
  have hm : 0 < s + q.b := by linarith [neg_le_abs q.b]
  have h2a : 0 < 2 * q.a := by positivity
  have hx : q.upperRoot * (2 * q.a) = - q.b + s := div_mul_cancel₀ _ h2a.ne'
  have hid (x : ℝ) : 4 * q.a * q.eval x =
      (2 * q.a * x + q.b - s) * (2 * q.a * x + q.b + s) := by
    unfold ShiftQuadratic.eval
    nlinarith only [hs]
  refine ⟨div_pos (by linarith) h2a, ?_, ?_⟩
  · have h := hid q.upperRoot
    rw [show 2 * q.a * q.upperRoot + q.b - s = 0 by linarith only [hx], zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  · intro x hx0
    have hright : 0 < 2 * q.a * x + q.b + s := by linarith [mul_nonneg h2a.le hx0]
    rw [← mul_le_mul_iff_of_pos_left (show 0 < 4 * q.a by positivity), mul_zero, hid,
      ← zero_mul (2 * q.a * x + q.b + s), mul_le_mul_iff_left₀ hright]
    change _ ↔ x ≤ (-q.b + s) / (2 * q.a)
    rw [le_div_iff₀ h2a]
    constructor <;> intro hh <;> linarith only [hh]

def longitudinalShiftConstraint {ℓ : ℕ} (c : Fin ℓ → ℝ) : ShiftQuadratic where
  a := ((ℓ : ℝ) + 1) * A_seq c - S_seq c ^ 2
  b := -2 * (midpointOverlap c - A_seq c) * S_seq c
  c := -midpointOverlap c * (midpointOverlap c - A_seq c)

def transverseShiftConstraint {ℓ : ℕ} (c : Fin ℓ → ℝ) : ShiftQuadratic where
  a := ℓ * Q_seq c - S_seq c ^ 2
  b := Q_seq c * (2 * S_seq c - midpointEnds c) - 2 * midpointOverlap c * S_seq c
  c := Q_seq c * A_seq (transverseWeight c 0) - midpointOverlap c ^ 2

theorem shiftConstraint_values {ℓ : ℕ} (c : Fin ℓ → ℝ) (β : ℝ) :
    let d := transverseWeight c β
    (longitudinalShiftConstraint c).eval β = A_seq c * Q_seq d - P_cd c d ^ 2 ∧
    (transverseShiftConstraint c).eval β = Q_seq c * A_seq d - P_cd c d ^ 2 := by
  dsimp only
  rw [transverseWeight_sq_sum, transverseWeight_overlap, transverseWeight_adjacent]
  constructor <;> simp only [ShiftQuadratic.eval, longitudinalShiftConstraint, transverseShiftConstraint] <;> ring

/-- Translation at the first active Knabe constraint. -/
def knabeShift {ℓ : ℕ} (c : Fin ℓ → ℝ) : ℝ :=
  min (longitudinalShiftConstraint c).upperRoot (transverseShiftConstraint c).upperRoot

/-- The minimum of the two positive roots is positive, satisfies both coefficient
inequalities, and attains equality for at least one of them. -/
theorem knabeShift_saturates {D ℓ : ℕ} (hD : 2 ≤ D) (c : Fin ℓ → ℝ)
    (h1a : 0 < (longitudinalShiftConstraint c).a) (h1c : (longitudinalShiftConstraint c).c < 0)
    (h2a : 0 < (transverseShiftConstraint c).a) (h2c : (transverseShiftConstraint c).c < 0) :
    let β := knabeShift c
    let d := transverseWeight c β
    0 < β ∧ max (K1 D c d) (K2 D c d) = K3 D c d := by
  obtain ⟨hp1, he1, hf1⟩ := ShiftQuadratic.upperRoot_spec _ h1a h1c
  obtain ⟨hp2, he2, hf2⟩ := ShiftQuadratic.upperRoot_spec _ h2a h2c
  let β := knabeShift c
  have hp : 0 < β := lt_min hp1 hp2
  have hh1 := (hf1 β hp.le).mpr (min_le_left _ _)
  have hh2 := (hf2 β hp.le).mpr (min_le_right _ _)
  have ⟨hv1, hv2⟩ := shiftConstraint_values c β
  let d := transverseWeight c β
  have hm : max (A_seq c * Q_seq d) (Q_seq c * A_seq d) = P_cd c d ^ 2 := by
    apply le_antisymm (max_le (by linarith only [hh1, hv1]) (by linarith only [hh2, hv2]))
    rcases le_total (longitudinalShiftConstraint c).upperRoot (transverseShiftConstraint c).upperRoot with h | h
    · have he : β = (longitudinalShiftConstraint c).upperRoot := min_eq_left h
      apply le_trans _ (le_max_left _ _)
      change P_cd c (transverseWeight c β) ^ 2 ≤ A_seq c * Q_seq (transverseWeight c β)
      rw [← he] at he1; linarith only [hv1, he1]
    · have he : β = (transverseShiftConstraint c).upperRoot := min_eq_right h
      apply le_trans _ (le_max_right _ _)
      change P_cd c (transverseWeight c β) ^ 2 ≤ Q_seq c * A_seq (transverseWeight c β)
      rw [← he] at he2; linarith only [hv2, he2]
  refine ⟨hp, ?_⟩
  change max (K1 D c d) (K2 D c d) = K3 D c d
  have hnonneg : 0 ≤ Q_seq d := Finset.sum_nonneg fun i _ => sq_nonneg _
  unfold K1 K2 K3
  rw [show D - 1 = D - 2 + 1 by omega, pow_succ, ← mul_assoc, mul_right_comm (A_seq c),
    ← max_mul_of_nonneg _ _ (pow_nonneg hnonneg _), hm]

/-! ### Geometric moments and the finite-box prefactor -/

/-- Weight lost at the two ends of the box. -/
def boundaryLayer (ℓ : ℕ) (r : ℝ) (i : Fin ℓ) : ℝ :=
  (r ^ (i.val + 1) + r ^ (ℓ - i.val)) / (1 + r ^ (ℓ + 1))

theorem boundaryLayer_sum (ℓ : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    S_seq (boundaryLayer ℓ r) = G1_geom ℓ r := by
  simp only [S_seq, boundaryLayer, ← Finset.sum_div, Finset.sum_add_distrib,
    sum_pow_succ ℓ hr1.ne, sum_pow_rev ℓ hr1.ne, G1_geom]
  field_simp; ring

/-- Squaring the two geometric tails leaves a constant cross term. -/
theorem boundaryLayer_sq_sum (ℓ : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Q_seq (boundaryLayer ℓ r) =
      (2 * (r ^ 2 * (1 - (r ^ 2) ^ ℓ) / (1 - r ^ 2)) +
        2 * ℓ * r ^ (ℓ + 1)) / (1 + r ^ (ℓ + 1)) ^ 2 := by
  have hr2 := (pow_lt_one₀ hr.le hr1 (by decide : 2 ≠ 0)).ne
  unfold Q_seq boundaryLayer
  simp only [div_pow, ← Finset.sum_div]
  congr 1
  calc
    _ = ∑ i : Fin ℓ, ((r ^ 2) ^ (i.val + 1) + (r ^ 2) ^ (ℓ - i.val) + 2 * r ^ (ℓ + 1)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h : r ^ (ℓ + 1) = r ^ (i.val + 1) * r ^ (ℓ - i.val) := by
        rw [← pow_add]; congr 1; omega
      rw [h, pow_right_comm, pow_right_comm r 2]; ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, sum_pow_succ ℓ hr2, sum_pow_rev ℓ hr2, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

theorem helmholtzWeight_moments (ℓ : ℕ) (r : ℝ) :
    let c := helmholtzWeight ℓ r
    let g := boundaryLayer ℓ r
    S_seq c = ℓ - S_seq g ∧ Q_seq c = ℓ - 2 * S_seq g + Q_seq g := by
  let g := boundaryLayer ℓ r
  have h (i : Fin ℓ) : helmholtzWeight ℓ r i = 1 - g i := rfl
  constructor
  · simp [S_seq, h, Finset.sum_sub_distrib, g]
  · unfold Q_seq S_seq
    simp only [h, sub_sq, one_pow, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, g]

/-- The decay ratio at scale `K`. The choice in Theorem 2A is `K = D + 5`. -/
def helmholtzRatio (ℓ : ℕ) (K : ℝ) : ℝ := ℓ / (ℓ + K)

private theorem helmholtzRatio_mem {ℓ : ℕ} {K : ℝ} (hℓ : 0 < (ℓ : ℝ)) (hK : 0 < K) :
    0 < helmholtzRatio ℓ K ∧ helmholtzRatio ℓ K < 1 := by
  unfold helmholtzRatio
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- Exponential suppression of the overlap of the two boundary layers. -/
theorem helmholtzRatio_pow_le {ℓ : ℕ} {K : ℝ} (hK : 0 < K) (hℓ : 4 * K ≤ ℓ) :
    helmholtzRatio ℓ K ^ (ℓ + 1) ≤ Real.exp (-(4 * K / 5)) := by
  have hl : 0 < (ℓ : ℝ) := by linarith
  have hd : 0 < (ℓ : ℝ) + K := by positivity
  have hr := (helmholtzRatio_mem hl hK).1
  have he : helmholtzRatio ℓ K ≤ Real.exp (-(K / (ℓ + K))) := by
    rw [show helmholtzRatio ℓ K = 1 - K / (ℓ + K) by unfold helmholtzRatio; field_simp; ring]
    exact Real.one_sub_le_exp_neg _
  refine (pow_le_pow_left₀ hr.le he (ℓ + 1)).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_add_one]
  have hfrac : 4 / 5 ≤ ((ℓ : ℝ) + 1) / (ℓ + K) := (le_div_iff₀ hd).mpr (by linarith)
  have := mul_le_mul_of_nonneg_right hfrac hK.le
  simp only [div_eq_mul_inv] at this ⊢
  linarith only [this]

/-- Uniform polynomial envelope on the exponentially small tail for `K ≥ 7`. -/
theorem helmholtzRatio_tail_bounds {ℓ : ℕ} {K : ℝ} (hK : 7 ≤ K) (hℓ : 4 * K ≤ ℓ) :
    let P := helmholtzRatio ℓ K ^ (ℓ + 1)
    P ≤ 1 / 200 ∧ (2 * K ^ 3 + 18 * K) * P ≤ 4 := by
  let P := helmholtzRatio ℓ K ^ (ℓ + 1)
  have hk : 0 < K := by linarith
  have ht : P ≤ Real.exp (-(4 * K / 5)) := helmholtzRatio_pow_le hk hℓ
  have he0 : 250 ≤ Real.exp (5.6 : ℝ) := by dyadic_interval [prec := 14]
  have hp1 : P * Real.exp (4 * K / 5) ≤ 1 := by
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at ht
    exact ht
  have he1 : 250 ≤ Real.exp (4 * K / 5) :=
    he0.trans (Real.exp_le_exp.mpr (by linarith))
  have hp : 0 ≤ P := pow_nonneg (helmholtzRatio_mem (by linarith) hk).1.le _
  refine ⟨by nlinarith only [hp1, mul_nonneg hp (sub_nonneg.mpr he1), hp], ?_⟩
  let t := K - 7
  have ht0 : 0 ≤ t := sub_nonneg.mpr hK
  have hex : 1 + 4 * t / 15 ≤ Real.exp (4 * t / 15) := by linarith [Real.add_one_le_exp (4 * t / 15)]
  have hpow := pow_le_pow_left₀ (show 0 ≤ 1 + 4 * t / 15 by positivity) hex 3
  have hg := mul_le_mul he0 hpow (by positivity) (Real.exp_pos _).le
  rw [← Real.exp_nat_mul, ← Real.exp_add,
    show (5.6 : ℝ) + (3 : ℕ) * (4 * t / 15) = 4 * K / 5 by dsimp [t]; ring] at hg
  have hpoly : 2 * K ^ 3 + 18 * K ≤ 4 * (250 * (1 + 4 * t / 15) ^ 3) := by
    rw [show K = t + 7 by dsimp [t]; ring]
    nlinarith only [ht0, sq_nonneg t, pow_nonneg ht0 3]
  nlinarith only [mul_le_mul_of_nonneg_right (hpoly.trans (mul_le_mul_of_nonneg_left hg (by norm_num))) hp, hp1]

/-- Moment bounds for the geometric boundary layers. The first moment controls
the mean; the second controls its loss under normalization. -/
private theorem boundaryLayer_mean_bounds {ℓ : ℕ} {K : ℝ} (hK : 7 ≤ K) (hℓ : 4 * K ≤ ℓ) :
    let r := helmholtzRatio ℓ K
    let P := r ^ (ℓ + 1)
    let g := boundaryLayer ℓ r
    S_seq g / ℓ ≤ 2 / K ∧ 2 / K * (1 - 9 * P / 4) ≤ S_seq g / ℓ ∧
      Q_seq g / ℓ ≤ 1 / K + 2 * P := by
  intro r P g
  have hk : 0 < K := by linarith
  have hl : 0 < (ℓ : ℝ) := by linarith
  obtain ⟨hr, hr1⟩ := helmholtzRatio_mem hl hk
  change 0 < r at hr
  change r < 1 at hr1
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hp : 0 ≤ P := (pow_pos hr _).le
  have hd : 0 < 1 + P := by positivity
  have h4 : 4 / 5 ≤ r := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hpℓ : r ^ ℓ ≤ 5 / 4 * P := by
    dsimp only [P]; rw [pow_succ]; nlinarith only [mul_le_mul_of_nonneg_left h4 (pow_nonneg hr.le ℓ)]
  have hid : r * K = (ℓ : ℝ) * (1 - r) := by
    dsimp [r, helmholtzRatio]; field_simp; ring
  have heq : S_seq g / ℓ = 2 / K * ((1 - r ^ ℓ) / (1 + P)) := by
    rw [boundaryLayer_sum ℓ hr hr1]
    change (2 * r * (1 - r ^ ℓ) / ((1 - r) * (1 + P))) / ℓ = _
    field_simp
    nlinarith only [hid, congrArg (· * r ^ ℓ) hid]
  rw [heq]
  refine ⟨?_, ?_, ?_⟩
  · have hb : (1 - r ^ ℓ) / (1 + P) ≤ 1 := (div_le_one hd).mpr (by linarith [pow_nonneg hr.le ℓ])
    simpa using mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 / K by positivity)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [le_div_iff₀ hd]
    nlinarith only [hpℓ, sq_nonneg P]
  · have hge : 0 < 1 - r ^ 2 := sub_pos.mpr (pow_lt_one₀ hr.le hr1 (by decide))
    have hbase : 2 * r ^ 2 / (1 - r ^ 2) ≤ (ℓ : ℝ) / K := by
      rw [div_le_div_iff₀ hge hk]
      nlinarith only [hid, congrArg (· * r) hid, mul_nonneg (show 0 ≤ (ℓ : ℝ) by positivity) (sq_nonneg (1-r))]
    have hgeom : 2 * (r ^ 2 * (1 - (r ^ 2) ^ ℓ) / (1 - r ^ 2)) ≤ (ℓ : ℝ) / K := by
      refine le_trans ?_ hbase
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hge]
      nlinarith only [mul_nonneg (sq_nonneg r) (pow_nonneg (sq_nonneg r) ℓ)]
    rw [boundaryLayer_sq_sum ℓ hr hr1]
    apply (div_le_iff₀ hl).mpr
    apply (div_le_iff₀ (sq_pos_of_pos hd)).mpr
    have hh : 1 ≤ (1 + P) ^ 2 := by nlinarith [sq_nonneg P]
    calc
      _ ≤ (ℓ : ℝ) / K + 2 * ℓ * P := by linarith only [hgeom]
      _ = (1 / K + 2 * P) * ℓ := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hh

/-- The reciprocal squared normalized mean of the longitudinal profile costs
at most a factor `1 + 1/K`. -/
theorem helmholtzWeight_mean_ratio {ℓ : ℕ} {K : ℝ} (hK : 7 ≤ K) (hℓ : 4 * K ≤ ℓ) :
    let c := helmholtzWeight ℓ (helmholtzRatio ℓ K)
    (ℓ : ℝ) * Q_seq c ≤ (1 + 1 / K) * S_seq c ^ 2 := by
  let r := helmholtzRatio ℓ K
  let g := boundaryLayer ℓ r
  let P := r ^ (ℓ + 1)
  let u := S_seq g / ℓ
  let v := Q_seq g / ℓ
  have hk : 0 < K := by linarith
  have hl : (0 : ℝ) < ℓ := by linarith
  obtain ⟨hup, hlo, hv⟩ := boundaryLayer_mean_bounds hK hℓ
  change u ≤ 2 / K at hup
  change 2 / K * (1 - 9 * P / 4) ≤ u at hlo
  change v ≤ 1 / K + 2 * P at hv
  obtain ⟨ht, ht'⟩ := helmholtzRatio_tail_bounds hK hℓ
  change P ≤ 1 / 200 at ht
  change (2 * K ^ 3 + 18 * K) * P ≤ 4 at ht'
  have hu1 : 0 ≤ 1 - 9 * P / 4 := by linarith
  have hh := pow_le_pow_left₀ (mul_nonneg (by positivity : 0 ≤ 2 / K) hu1) hlo 2
  have hu2 : 4 / K ^ 2 * (1 - 9 * P / 2) ≤ u ^ 2 := by
    refine le_trans ?_ hh
    field_simp
    nlinarith only [sq_nonneg P]
  have hmean : (1 - 2 / K) ^ 2 ≤ (1 - u) ^ 2 := by
    apply pow_le_pow_left₀ _ (sub_le_sub_left hup 1)
    rw [sub_nonneg, div_le_one hk]; linarith
  have hvar : v - u ^ 2 ≤ (1 - u) ^ 2 / K := by
    refine le_trans (sub_le_sub hv hu2) (le_trans ?_ (div_le_div_of_nonneg_right hmean hk.le))
    field_simp
    linarith only [ht']
  have ⟨hS,hQ⟩ := helmholtzWeight_moments ℓ r
  have hgu : u * ℓ = S_seq g := div_mul_cancel₀ _ hl.ne'
  have hgv : v * ℓ = Q_seq g := div_mul_cancel₀ _ hl.ne'
  change (ℓ : ℝ) * Q_seq (helmholtzWeight ℓ r) ≤ _
  rw [hS, hQ, ← hgu, ← hgv]
  have h := mul_le_mul_of_nonneg_right hvar (sq_nonneg (ℓ : ℝ))
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

/-- Midpoint averaging and any nonnegative translation improve the squared
normalized mean relative to the zero-padded longitudinal vector. -/
theorem transverseWeight_mean_sq_ge {ℓ : ℕ} {c : Fin ℓ → ℝ} (hc : 0 ≤ S_seq c)
    {β : ℝ} (hβ : 0 ≤ β) :
    let d := transverseWeight c β
    S_seq c ^ 2 * Q_seq d ≤ S_seq d ^ 2 * Q_seq c := by
  dsimp only
  rw [transverseWeight_sum, transverseWeight_sq_sum]
  have hQ : 0 ≤ Q_seq c := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hvar : 0 ≤ ((ℓ : ℝ) + 1) * Q_seq c - S_seq c ^ 2 := by linarith [S_sq_le_mul_Q c]
  have hmid : midpointOverlap c ≤ Q_seq c := by unfold midpointOverlap; linarith [Q_sub_A_nonneg c]
  nlinarith only [mul_nonneg (sq_nonneg (S_seq c)) (sub_nonneg.mpr hmid),
    mul_nonneg (mul_nonneg hc hβ) hvar,
    mul_nonneg (mul_nonneg (show 0 ≤ (ℓ : ℝ) + 1 by positivity) (sq_nonneg β)) hvar]

theorem overlap_sq_le {ℓ : ℕ} (c : Fin ℓ → ℝ) (d : Fin (ℓ + 1) → ℝ) :
    P_cd c d ^ 2 ≤ Q_seq c * Q_seq d := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun i => d i.castSucc)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun i _ => sq_nonneg (c i)))
  unfold Q_seq
  rw [Fin.sum_univ_castSucc (fun i => d i ^ 2)]
  linarith [sq_nonneg (d (Fin.last ℓ))]

/-- Product prefactor estimate in terms of the reciprocal longitudinal mean.
It applies to every nonnegative transverse translation. -/
theorem transverseWeight_prefactor_bound {D ℓ : ℕ} (hD : 2 ≤ D) (hℓ : 0 < ℓ)
    {c : Fin ℓ → ℝ} (hc : PosSymmUnimodal ℓ c) {β R : ℝ} (hβ : 0 ≤ β) (hR : 0 < R)
    (hratio : ℓ * Q_seq c ≤ R * S_seq c ^ 2) :
    1 / (R ^ D * (1 + 1 / (ℓ : ℝ)) ^ (D - 1)) ≤ gapPrefactor D c (transverseWeight c β) := by
  let d := transverseWeight c β
  let n := (ℓ : ℝ) + 1
  let T := 1 + 1 / (ℓ : ℝ)
  have hl : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hn : 0 < n := by positivity
  have hT : 0 < T := by positivity
  have hTl : T * ℓ = n := by dsimp [T,n]; field_simp
  have hd := (transverseWeight_posSymmUnimodal hℓ hc hβ).pos
  have hSc := S_pos_of_pos hℓ hc.pos
  have hQd : 0 < Q_seq d := Q_pos_of_pos (Nat.succ_pos _) hd
  have hP : 0 < P_cd c d := by
    unfold P_cd
    exact Finset.sum_pos (fun i _ => mul_pos (hc.pos i) (hd _)) ⟨⟨0,hℓ⟩, mem_univ _⟩
  have hK3 : 0 < K3 D c d := mul_pos (sq_pos_of_pos hP) (pow_pos hQd _)
  have hK30 : K3 D c d ≤ K0 D c d := by
    have hh := mul_le_mul_of_nonneg_right (overlap_sq_le c d) (pow_nonneg hQd.le (D-2))
    unfold K3 K0; rw [show D-1 = (D-2)+1 by omega, pow_succ' (Q_seq d)]; linarith only [hh]
  have hTd : n * Q_seq d ≤ R * T * S_seq d ^ 2 := by
    apply le_of_mul_le_mul_right (a := S_seq c ^ 2) _ (sq_pos_of_pos hSc)
    have h := transverseWeight_mean_sq_ge hSc.le hβ
    calc
      n * Q_seq d * S_seq c ^ 2 = n * (S_seq c ^ 2 * Q_seq d) := by ring
      _ ≤ n * (S_seq d ^ 2 * Q_seq c) := by gcongr
      _ = (T * S_seq d ^ 2) * (ℓ * Q_seq c) := by rw [← hTl]; ring
      _ ≤ (T * S_seq d ^ 2) * (R * S_seq c ^ 2) := by gcongr
      _ = _ := by ring
  change 1 / (R ^ D * T ^ (D - 1)) ≤ K4 D c d / K3 D c d
  rw [div_le_div_iff₀ (by positivity) hK3, one_mul]
  refine hK30.trans ?_
  have hh := mul_le_mul hratio (pow_le_pow_left₀ (mul_nonneg hn.le hQd.le) hTd (D-1))
    (pow_nonneg (mul_nonneg hn.le hQd.le) _) (mul_nonneg hR.le (sq_nonneg _))
  unfold K4 K0
  change _ ≤ _ / ((ℓ : ℝ) * n ^ (D - 1)) * _
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), pow_mul,
    show R ^ D = R * R ^ (D - 1) by rw [← pow_succ', show D-1+1 = D by omega]]
  simp only [mul_pow] at hh
  linarith only [hh]

/-- Theorem 2A, prefactor. For `K = D+5` the explicit lower bound holds
uniformly over the nonnegative transverse translations. -/
theorem helmholtz_prefactor_lower_bound {D ℓ : ℕ} (hD : 2 ≤ D) (hℓ : 4 * (D + 5) ≤ ℓ)
    {β : ℝ} (hβ : 0 ≤ β) :
    let c := helmholtzWeight ℓ (helmholtzRatio ℓ (D + 5))
    let d := transverseWeight c β
    1 / ((1 + 1 / (D + 5 : ℝ)) ^ D * (1 + 1 / (ℓ : ℝ)) ^ (D - 1)) ≤ gapPrefactor D c d := by
  have hK : (7 : ℝ) ≤ D + 5 := by exact_mod_cast (show 7 ≤ D + 5 by omega)
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hLK : 4 * ((D : ℝ) + 5) ≤ ℓ := by exact_mod_cast hℓ
  obtain ⟨hr, hr1⟩ := helmholtzRatio_mem hl (by linarith : (0 : ℝ) < D + 5)
  exact transverseWeight_prefactor_bound hD (by omega) (helmholtzWeight_posSymmUnimodal ℓ hr hr1)
    hβ (by positivity) (helmholtzWeight_mean_ratio hK hLK)

/-- The prefactor exceeds the exponential lower bound in Theorem 2A. -/
theorem helmholtz_prefactor_exp_bound {D ℓ : ℕ} (hD : 2 ≤ D) (hℓ : 4 * (D + 5) ≤ ℓ)
    {β : ℝ} (hβ : 0 ≤ β) :
    let c := helmholtzWeight ℓ (helmholtzRatio ℓ (D + 5))
    Real.exp (-1) * Real.exp (-((D - 1 : ℕ) : ℝ) / ℓ) ≤ gapPrefactor D c (transverseWeight c β) := by
  refine le_trans ?_ (helmholtz_prefactor_lower_bound hD hℓ hβ)
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hbound (x : ℝ) (hx : 0 ≤ x) (m : ℕ) : (1 + x) ^ m ≤ Real.exp (m * x) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) m
  have h1 := hbound (1 / ((D : ℝ) + 5)) (by positivity) D
  have h2 := hbound (1 / (ℓ : ℝ)) (by positivity) (D-1)
  have hDk : (D : ℝ) * (1 / (D + 5)) ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hp := mul_le_mul (h1.trans (Real.exp_le_exp.mpr hDk)) h2 (by positivity) (Real.exp_pos _).le
  rw [mul_one_div] at hp
  rw [neg_div, Real.exp_neg, Real.exp_neg, ← mul_inv, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) hp

/-! ### Dirichlet energy before and after midpoint averaging -/

/-- Forward differences across all bonds, including both boundary bonds. -/
private def edgeDiff {ℓ : ℕ} (c : Fin ℓ → ℝ) (i : Fin (ℓ + 1)) : ℝ :=
  cPad c (i.val + 1) - cPad c i.val

private theorem edgeDiff_sq_sum {ℓ : ℕ} (c : Fin ℓ → ℝ) :
    Q_seq (edgeDiff c) = 2 * (Q_seq c - A_seq c) := by
  rw [← dirichletBilin_self]
  unfold dirichletBilin Q_seq edgeDiff
  rw [← Fin.sum_univ_eq_sum_range (fun k => (cPad c (k+1) - cPad c k) * (cPad c (k+1) - cPad c k)) (ℓ+1)]
  simp only [sq]

private theorem edgeDiff_midpoint {ℓ : ℕ} (c : Fin ℓ → ℝ) :
    edgeDiff (transverseWeight c 0) = transverseWeight (edgeDiff c) 0 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change cPad _ 1 - cPad _ 0 = (cPad _ 0 + cPad _ 1) / 2 + 0
    rw [show cPad (transverseWeight c 0) 1 = transverseWeight c 0 0 from cPad_succ _ 0,
      show cPad (edgeDiff c) 1 = edgeDiff c 0 from cPad_succ _ 0]
    simp [transverseWeight, edgeDiff, cPad_zero]
  · change cPad _ (j.val + 2) - cPad _ (j.val + 1) = (cPad _ (j.val + 1) + cPad _ (j.val + 2)) / 2 + 0
    rw [cPad_succ, cPad_succ]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Fin.val_last, cPad_last, edgeDiff, transverseWeight, add_zero]
      ring
    · have h1 := cPad_succ (transverseWeight c 0) k.succ
      have h2 := cPad_succ (edgeDiff c) k.succ
      simp only [Fin.val_succ] at h1 h2
      simp only [Fin.val_castSucc, h1, h2, transverseWeight, edgeDiff, Fin.val_succ, add_zero]
      ring

private theorem helmholtzWeight_equation {ℓ : ℕ} {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (i : Fin ℓ) :
    let c := helmholtzWeight ℓ r
    2 * cPad c (i.val + 1) - cPad c i.val - cPad c (i.val + 2) =
      ((1 - r) ^ 2 / r) * (1 - c i) := by
  let c := helmholtzWeight ℓ r
  let t := r / (1 - r) ^ 2
  have ht : 0 < t := by have := sub_pos.mpr hr1; positivity
  have h (k : ℕ) : cPad (uHelm ℓ r) k = t * cPad c k := by
    unfold cPad; split <;> simp [uHelm, c, t, helmholtzWeight]
  have hEq := uHelm_helmholtz hr hr1 i
  simp only [h, show uHelm ℓ r i = t * c i from rfl] at hEq
  have hμ : ((1 - r) ^ 2 / r) * t = 1 := by
    have h1 := sub_pos.mpr hr1; dsimp [t]; field_simp
  apply mul_left_cancel₀ ht.ne'
  change t * (2 * cPad c _ - cPad c _ - cPad c _) = t * ((1-r)^2 / r * (1 - c i))
  linarith only [hEq, hμ]

theorem helmholtzWeight_energy {ℓ : ℕ} {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    let c := helmholtzWeight ℓ r
    2 * (Q_seq c - A_seq c) = ((1 - r) ^ 2 / r) * (S_seq c - Q_seq c) := by
  dsimp only
  rw [← dirichletBilin_self, dirichletBilin_eq_laplacian]
  simp_rw [helmholtzWeight_equation hr hr1]
  unfold S_seq Q_seq
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Exact energy lost through midpoint averaging. The correction contains the
two endpoint gradients and the squared interior Helmholtz forcing. -/
theorem helmholtzWeight_midpoint_energy {ℓ : ℕ} (hℓ : 0 < ℓ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    let c := helmholtzWeight ℓ r
    let d := transverseWeight c 0
    8 * ((Q_seq c - A_seq c) - (Q_seq d - A_seq d)) =
      2 * c ⟨0, hℓ⟩ ^ 2 + (((1-r)^2 / r) ^ 2) * Q_seq (boundaryLayer ℓ r) := by
  intro c d
  let g := edgeDiff c
  have hsm := edgeDiff_sq_sum d
  change Q_seq (edgeDiff (transverseWeight c 0)) = _ at hsm
  rw [edgeDiff_midpoint, transverseWeight_sq_sum] at hsm
  simp only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), midpointOverlap] at hsm
  have hQ := edgeDiff_sq_sum c
  have hE := edgeDiff_sq_sum g
  change Q_seq g = _ at hQ
  change (Q_seq g + A_seq g) / 2 = _ at hsm
  have hs := (helmholtzWeight_posSymmUnimodal ℓ hr hr1).symm ⟨0,hℓ⟩
  have hfirst : g 0 = c ⟨0,hℓ⟩ := by
    change cPad c 1 - cPad c 0 = _
    rw [cPad_zero, sub_zero]; exact cPad_succ c ⟨0,hℓ⟩
  have hlast : g (Fin.last ℓ) = - c ⟨0,hℓ⟩ := by
    change cPad c (ℓ + 1) - cPad c ℓ = _
    have hx := cPad_succ c ⟨ℓ-1,by omega⟩
    dsimp only at hx
    rw [show ℓ - 1 + 1 = ℓ by omega] at hx
    rw [cPad_last, hx, zero_sub]
    exact congrArg Neg.neg (by simpa using hs)
  have hinter (i : Fin ℓ) : g i.succ - g i.castSucc = -((1-r)^2 / r) * boundaryLayer ℓ r i := by
    have hh := helmholtzWeight_equation hr hr1 i
    change cPad c (i.val+2) - cPad c (i.val+1) - (cPad c (i.val+1) - cPad c i.val) = _
    change 2 * cPad c _ - cPad c _ - cPad c _ = ((1-r)^2/r) * (1 - (1 - boundaryLayer ℓ r i)) at hh
    linarith only [hh]
  have hsec : Q_seq (edgeDiff g) =
      2 * c ⟨0,hℓ⟩ ^ 2 + (((1-r)^2/r)^2) * Q_seq (boundaryLayer ℓ r) := by
    unfold Q_seq
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun i : Fin (ℓ+1) => edgeDiff g i.castSucc ^ 2)]
    have h0 : edgeDiff g (0 : Fin (ℓ+1)).castSucc = g 0 := by
      change cPad g 1 - cPad g 0 = _; rw [cPad_zero, sub_zero]; exact cPad_succ g 0
    have hl : edgeDiff g (Fin.last (ℓ+1)) = -g (Fin.last ℓ) := by
      change cPad g (ℓ+1+1) - cPad g (ℓ+1) = _
      rw [cPad_last, zero_sub]; exact congrArg Neg.neg (cPad_succ g (Fin.last ℓ))
    have hi (i : Fin ℓ) : edgeDiff g i.succ.castSucc = g i.succ - g i.castSucc := by
      exact congrArg₂ (· - ·) (cPad_succ g i.succ) (cPad_succ g i.castSucc)
    simp only [h0, hl, hi, hinter, hfirst, hlast, neg_neg, mul_pow, neg_sq, ← Finset.mul_sum]
    ring
  linarith only [hsm, hQ, hE, hsec]

/-- Closed form for the difference of the first two boundary-layer moments. -/
private lemma boundaryLayer_sum_sub_sq {ℓ : ℕ} {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    let P := r ^ (ℓ + 1)
    S_seq (boundaryLayer ℓ r) - Q_seq (boundaryLayer ℓ r) =
      (2 * r / (1-r^2)) * ((1-P)/(1+P)) - 2 * (ℓ+1) * P / (1+P)^2 := by
  dsimp only
  rw [boundaryLayer_sum ℓ hr hr1, boundaryLayer_sq_sum ℓ hr hr1]
  unfold G1_geom
  rw [pow_succ r ℓ, pow_right_comm r 2 ℓ]
  have h1 := sub_pos.mpr hr1
  have h2 := sub_pos.mpr (pow_lt_one₀ hr.le hr1 (by decide : 2 ≠ 0))
  field_simp
  ring

/-- Pointwise bounds used to control the two positive roots and the error from
the active transverse constraint. All estimates are relative to the box scale. -/
private theorem helmholtzWeight_box_estimates {ℓ : ℕ} {K : ℝ} (hK : 7 ≤ K) (hℓ : 4 * K ≤ ℓ) :
    let r := helmholtzRatio ℓ K
    let c := helmholtzWeight ℓ r
    let E := Q_seq c - A_seq c
    let W := 8 * (E - (midpointOverlap c - A_seq (transverseWeight c 0)))
    (ℓ : ℝ) * (1 - 2 / K) ≤ S_seq c ∧ S_seq c ≤ ℓ ∧ ℓ / 2 ≤ Q_seq c ∧ Q_seq c ≤ ℓ ∧
    K / (5 * ℓ) ≤ E ∧ E ≤ K / (2 * ℓ) ∧ W ≤ (5/2) * (K / ℓ) ^ 2 ∧
    ℓ ^ 2 / (4 * K) ≤ (ℓ : ℝ) * Q_seq c - S_seq c ^ 2 := by
  intro r c E W
  let l := (ℓ : ℝ)
  let P := r ^ (ℓ+1)
  let g := boundaryLayer ℓ r
  let μ := (1-r)^2/r
  have hk : 0 < K := by linarith
  have hl : 0 < l := by dsimp [l]; linarith
  have hlN : 0 < ℓ := Nat.cast_pos.mp hl
  have hden : 0 < l + K := by positivity
  obtain ⟨hr,hr1⟩ := helmholtzRatio_mem hl hk
  change 0 < r at hr
  change r < 1 at hr1
  have hp : 0 ≤ P := (pow_pos hr _).le
  obtain ⟨hp1, hp2⟩ := helmholtzRatio_tail_bounds hK hℓ
  change P ≤ 1 / 200 at hp1
  change (2 * K ^ 3 + 18 * K) * P ≤ 4 at hp2
  have hKP : K * P ≤ 1/20 := by
    have hK3 : 49 * K ≤ K ^ 3 := by nlinarith only [mul_nonneg hk.le (mul_nonneg (sub_nonneg.mpr hK) (show 0 ≤ K+7 by positivity))]
    nlinarith only [hp2, mul_le_mul_of_nonneg_right hK3 hp, mul_nonneg hk.le hp]
  have h1r : 1-r = K/(l+K) := by dsimp [r, helmholtzRatio, l]; field_simp; ring
  have hμ : μ = K^2 / (l*(l+K)) := by
    dsimp only [μ]; rw [h1r]; dsimp [r,helmholtzRatio,l]; field_simp
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have hμle : μ ≤ (K/l)^2 := by
    rw [hμ,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sq_nonneg K) (mul_nonneg hl.le hk.le)]
  obtain ⟨hup,hlo,hv⟩ := boundaryLayer_mean_bounds hK hℓ
  change S_seq g / l ≤ 2 / K at hup
  change 2 / K * (1 - 9 * P / 4) ≤ S_seq g / l at hlo
  change Q_seq g / l ≤ 1 / K + 2 * P at hv
  have hgpos : 0 ≤ S_seq g := Finset.sum_nonneg fun i _ => by dsimp [g,boundaryLayer]; positivity
  have hSu := (div_le_iff₀ hl).mp hup
  have hSl := (le_div_iff₀ hl).mp hlo
  have hQu := (div_le_iff₀ hl).mp hv
  obtain ⟨hs,hq⟩ := helmholtzWeight_moments ℓ r
  change S_seq c = l - S_seq g at hs
  change Q_seq c = l - 2*S_seq g + Q_seq g at hq
  have hSlo : l * (1 - 2/K) ≤ S_seq c := by linarith only [hs,hSu]
  have hSle : S_seq c ≤ l := by linarith only [hs,hgpos]
  have hhalf : 5/7 ≤ 1 - 2/K := by field_simp; linarith only [hK]
  have hQlo : l/2 ≤ Q_seq c := by
    have hh := pow_le_pow_left₀ (show 0 ≤ l * (5/7) by positivity)
      ((mul_le_mul_of_nonneg_left hhalf hl.le).trans hSlo) 2
    apply le_of_mul_le_mul_left (a := l) _ hl
    nlinarith only [hh,S_sq_le_mul_Q c, sq_nonneg l, show l = (ℓ : ℝ) from rfl]
  have hcle (i : Fin ℓ) : c i ≤ 1 := by
    change 1 - _ ≤ 1
    have hg : 0 ≤ boundaryLayer ℓ r i := by dsimp [boundaryLayer]; positivity
    change 1 - boundaryLayer ℓ r i ≤ 1; linarith
  have hc := helmholtzWeight_posSymmUnimodal ℓ hr hr1
  have hQle : Q_seq c ≤ l := by
    calc
      Q_seq c ≤ ∑ _i : Fin ℓ, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
        pow_le_one₀ (hc.nonneg i) (hcle i)
      _ = l := by simp [l]
  have he := helmholtzWeight_energy (ℓ := ℓ) hr hr1
  change 2 * E = μ * (S_seq c - Q_seq c) at he
  have hEN : 2 * E = μ * (S_seq g - Q_seq g) := by rw [he, hs, hq]; ring
  have hElow : K / (5*l) ≤ E := by
    have hdiff : l / (2*K) ≤ S_seq g - Q_seq g := by
      refine le_trans ?_ (sub_le_sub hSl hQu)
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hKP hl.le, mul_le_mul_of_nonneg_right hp1 hl.le, hl]
    have hh := mul_le_mul_of_nonneg_left hdiff hμ0.le
    rw [← hEN, hμ] at hh
    have hstep : K / (4*(l+K)) ≤ E := by
      rw [show K^2/(l*(l+K))*(l/(2*K)) = K/(2*(l+K)) by field_simp] at hh
      field_simp at hh ⊢
      linarith only [hh]
    exact (div_le_div_of_nonneg_left hk.le (by positivity) (by dsimp [l] at *; linarith only [hℓ])).trans hstep
  have hEup : E ≤ K / (2*l) := by
    have hsum := boundaryLayer_sum_sub_sq (ℓ := ℓ) hr hr1
    have hge : 0 < 1-r^2 := sub_pos.mpr (pow_lt_one₀ hr.le hr1 (by decide))
    have hf : (1-P)/(1+P) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hnn : 0 ≤ 2*(l+1)*P/(1+P)^2 := by positivity
    have hh : S_seq g - Q_seq g ≤ 2*r/(1-r^2) := by
      change _ = 2*r/(1-r^2)*((1-P)/(1+P))-2*(l+1)*P/(1+P)^2 at hsum
      nlinarith only [hsum, hnn, mul_le_mul_of_nonneg_left hf (show 0 ≤ 2*r/(1-r^2) by positivity)]
    have hbound := mul_le_mul_of_nonneg_left hh hμ0.le
    rw [← hEN] at hbound
    have hid : μ * (2*r/(1-r^2)) = 2*K/(2*l+K) := by
      have hr' : r = l/(l+K) := rfl
      calc
        _ = 2 * (1-r)/(1+r) := by
          dsimp only [μ]; field_simp [hge.ne']; ring
        _ = _ := by rw [h1r,hr']; field_simp; ring
    rw [hid] at hbound
    have hlast : 2*K/(2*l+K) ≤ 2*(K/(2*l)) := by
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    linarith only [hlast,hbound]
  have hW : W ≤ (5/2)*(K/l)^2 := by
    have hh := helmholtzWeight_midpoint_energy hlN hr hr1
    simp only [transverseWeight_sq_sum, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] at hh
    change W = 2 * c ⟨0,hlN⟩^2 + μ^2 * Q_seq g at hh
    have hc0 : c ⟨0,hlN⟩ ≤ K/l := by
      have hx : c ⟨0,hlN⟩ = (1-r)*(1-r^ℓ)/(1+P) := by
        dsimp [c,helmholtzWeight,P]; simp only [pow_one]
        field_simp; rw [pow_succ]; ring
      rw [hx,mul_div_assoc, h1r]
      have hf : (1-r^ℓ)/(1+P) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [pow_nonneg hr.le ℓ])
      exact (mul_le_of_le_one_right (by positivity) hf).trans
        (div_le_div_of_nonneg_left hk.le hl (by linarith))
    have hG : Q_seq g ≤ 2*l/K := by
      refine hQu.trans ?_; field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hKP hl.le, hl]
    have hμG := mul_le_mul (pow_le_pow_left₀ hμ0.le hμle 2) hG
      (show 0 ≤ Q_seq g from Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)
    have hsmall : K/l ≤ 1/4 := (div_le_iff₀ hl).mpr (by change 4*K ≤ l at hℓ; linarith)
    have hcube : 2*(K/l)^3 ≤ (1/2)*(K/l)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hsmall (sq_nonneg (K/l))]
    rw [show ((K/l)^2)^2*(2*l/K) = 2*(K/l)^3 by field_simp] at hμG
    linarith only [hh,pow_le_pow_left₀ (hc.nonneg ⟨0,hlN⟩) hc0 2,hμG,hcube]
  refine ⟨hSlo,hSle,hQlo,hQle,hElow,hEup,hW,?_⟩
  have h4 : 4/5 ≤ r := (le_div_iff₀ hden).mpr (by change 4*K ≤ l at hℓ; linarith)
  have hpℓ : r^ℓ ≤ 1/160 := by
    have hh := mul_le_mul_of_nonneg_left h4 (pow_nonneg hr.le ℓ)
    change r^(ℓ+1) ≤ 1/200 at hp1
    rw [pow_succ] at hp1; nlinarith only [hp1,hh]
  have hGlo : (17/20) * l / K ≤ Q_seq g := by
    rw [boundaryLayer_sq_sum ℓ hr hr1]
    have hge : 0 < 1-r^2 := sub_pos.mpr (pow_lt_one₀ hr.le hr1 (by decide))
    have hcoef : (8/9)*l/K ≤ 2*r^2/(1-r^2) := by
      have hid : r*K = l*(1-r) := by dsimp [r,l,helmholtzRatio]; field_simp; ring
      rw [div_le_div_iff₀ hk hge]
      nlinarith only [congrArg (· * r) hid, mul_nonneg (mul_nonneg hl.le (sub_nonneg.mpr hr1.le)) (sub_nonneg.mpr h4)]
    have hf : (17/20) * (1+P)^2 ≤ (8/9) * (1-(r^2)^ℓ) := by
      rw [pow_right_comm]
      nlinarith only [pow_le_pow_left₀ (show 0 ≤ 1+P by positivity) (add_le_add_right hp1 1) 2,
        pow_le_pow_left₀ (pow_nonneg hr.le ℓ) hpℓ 2]
    have hmul := mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr (pow_le_one₀ (n := ℓ) (sq_nonneg r) (pow_le_one₀ hr.le hr1.le)))
    apply (le_div_iff₀ (show 0 < (1+P)^2 by positivity)).mpr
    have hpos : 0 ≤ 2*l*P := by positivity
    have hh := mul_le_mul_of_nonneg_left hf (div_nonneg hl.le hk.le)
    simp only [div_eq_mul_inv] at hh hmul ⊢
    linarith only [hh, hmul, hpos]
  have hSu2 := pow_le_pow_left₀ hgpos hSu 2
  have hvar : l * Q_seq c - S_seq c ^ 2 = l * Q_seq g - S_seq g ^ 2 := by rw [hs,hq]; ring
  rw [hvar]
  refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left hGlo hl.le) hSu2)
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg l) (sub_nonneg.mpr hK), sq_nonneg l]

/-- Root selection at the explicit finite-box scales. The last estimate bounds
the residual contribution of the transverse constraint in units of the
longitudinal Dirichlet energy. -/
theorem helmholtz_shift_estimates {D ℓ : ℕ} {K : ℝ} (hD : 2 ≤ D) (hK : 7 ≤ K)
    (hℓ : 4 * K ≤ ℓ) :
    let c := helmholtzWeight ℓ (helmholtzRatio ℓ K)
    let β := knabeShift c
    let d := transverseWeight c β
    0 < β ∧ β ≤ 2 * K / ℓ ∧ max (K1 D c d) (K2 D c d) = K3 D c d ∧
      P_cd c d ^ 2 / Q_seq d - A_seq c ≤ (18 * K / ℓ) * (Q_seq c - A_seq c) := by
  intro c β d
  let l := (ℓ : ℝ)
  let x := K/l
  let E := Q_seq c - A_seq c
  let H := midpointOverlap c
  let W := 8 * (E - (H - A_seq (transverseWeight c 0)))
  have hk : 0 < K := by linarith
  change 4*K ≤ l at hℓ
  have hl : 0 < l := by linarith
  have hlN : 0 < ℓ := Nat.cast_pos.mp hl
  have hx : 0 < x := div_pos hk hl
  have hxl : x*l = K := div_mul_cancel₀ _ hl.ne'
  have hsmall : x ≤ 1/4 := (div_le_iff₀ hl).mpr (by linarith)
  obtain ⟨hr,hr1⟩ := helmholtzRatio_mem hl hk
  have hc := helmholtzWeight_posSymmUnimodal ℓ hr hr1
  have hSc : 0 < S_seq c := S_pos_of_pos hlN hc.pos
  obtain ⟨_, hSle, hQlo, hQle, hElo, hEhi, hW, hvar⟩ := helmholtzWeight_box_estimates hK hℓ
  change S_seq c ≤ l at hSle
  change l / 2 ≤ Q_seq c at hQlo
  change Q_seq c ≤ l at hQle
  change K / (5*l) ≤ E at hElo
  change E ≤ K / (2*l) at hEhi
  change W ≤ (5/2)*x^2 at hW
  change l^2 / (4*K) ≤ l*Q_seq c - S_seq c^2 at hvar
  have hE1 : x/5 ≤ E := by simpa only [x,div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_comm,mul_left_comm] using hElo
  have hE2 : E ≤ x/2 := by simpa only [x,div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_comm,mul_left_comm] using hEhi
  have hE : 0 < E := lt_of_lt_of_le (by positivity) hE1
  have hdef : H = Q_seq c - E/2 := by dsimp only [H, E, midpointOverlap]; ring
  have hHlo : 3*l/8 ≤ H := by linarith only [hdef,hQlo,hE2,hsmall,hK,hℓ]
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hHlo
  have hHle : H ≤ l := by linarith only [hdef,hQle,hE]
  have hAH : H - A_seq c = E/2 := by dsimp only [H,midpointOverlap,E]; ring
  have hW4 : W ≤ 4*E := by
    nlinarith only [hW, mul_le_mul_of_nonneg_right hsmall hx.le, hE1,hx.le]
  let q₁ := longitudinalShiftConstraint c
  let q₂ := transverseShiftConstraint c
  have ha2low : l^2 / (4*K) ≤ q₂.a := hvar
  have ha1low : l^2 / (4*K) ≤ q₁.a := by
    have hEsmall : E ≤ 1/8 := by linarith only [hE2,hsmall]
    have hloc : 0 ≤ Q_seq c - (l+1)*E := by
      nlinarith only [hQlo,mul_le_mul_of_nonneg_left hEsmall (show 0 ≤ l+1 by positivity),hℓ,hK]
    change _ ≤ (l+1)*A_seq c - S_seq c^2
    dsimp only [E] at hloc
    linarith only [hvar,hloc]
  have ha1 : 0 < q₁.a := lt_of_lt_of_le (by positivity) ha1low
  have ha2 : 0 < q₂.a := lt_of_lt_of_le (by positivity) ha2low
  have h1c : q₁.c < 0 := by
    change -H*(H-A_seq c) < 0
    rw [hAH]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hH) (by positivity)
  have h2c : q₂.c < 0 := by
    change Q_seq c * A_seq (transverseWeight c 0) - H ^ 2 < 0
    have hid : Q_seq c * A_seq (transverseWeight c 0) - H ^ 2 =
        Q_seq c * (W/8 - E/2) - E^2/4 := by dsimp only [W]; rw [hdef]; ring
    rw [hid]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (by linarith only [hQlo,hl] : 0 ≤ Q_seq c)
      (show W/8-E/2 ≤ 0 by linarith only [hW4]), sq_pos_of_pos hE]
  obtain ⟨hβ,hsat⟩ := knabeShift_saturates hD c ha1 h1c ha2 h2c
  have hβle : β ≤ 2*x := by
    obtain ⟨_, _, hroot⟩ := q₁.upperRoot_spec ha1 h1c
    have hquad : K ≤ q₁.a * (2*x)^2 := by
      have hid : l^2 / (4*K) * (2*x)^2 = K := by dsimp only [x]; field_simp; norm_num
      simpa only [hid] using mul_le_mul_of_nonneg_right ha1low (sq_nonneg (2*x))
    have hlin : E * S_seq c * (2*x) ≤ K/4 := by
      have hh := mul_le_mul hE2 hSle hSc.le (by positivity)
      have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ 2*x by positivity)
      have hxid : x/2*l*(2*x) = K*x := by rw [← hxl]; ring
      rw [hxid] at hh'
      linarith only [hh',mul_le_mul_of_nonneg_left hsmall hk.le]
    have hconst : H*(E/2) ≤ K/4 := by
      have hh := mul_le_mul hHle (show E/2 ≤ x/4 by linarith) (by positivity) hl.le
      linarith only [hh,hxl]
    have hval : 0 < q₁.eval (2*x) := by
      change 0 < q₁.a * (2*x)^2 + (-2*(H-A_seq c)*S_seq c)*(2*x) + -H*(H-A_seq c)
      rw [hAH]; linarith only [hquad,hlin,hconst,hk]
    exact (min_le_left _ _).trans (le_of_lt (lt_of_not_ge (fun h =>
      hval.not_ge ((hroot _ (by positivity)).mpr h))))
  have hβbound : β ≤ 2*K/l := by simpa only [x,mul_div_assoc] using hβle
  refine ⟨hβ,hβbound,hsat,?_⟩
  have hd := (transverseWeight_posSymmUnimodal hlN hc hβ.le).pos
  have hQd : 0 < Q_seq d := Q_pos_of_pos (Nat.succ_pos _) hd
  have hQ : Q_seq d = H + 2*S_seq c*β+(l+1)*β^2 := transverseWeight_sq_sum c β
  have hAd := transverseWeight_adjacent c β
  change A_seq d = A_seq (transverseWeight c 0) + (2*S_seq c-midpointEnds c)*β+l*β^2 at hAd
  have hEnds : 0 ≤ midpointEnds c := by
    have hy := (transverseWeight_posSymmUnimodal hlN hc (β := 0) le_rfl).nonneg
    exact add_nonneg (hy _) (hy _)
  have hHq : H ≤ Q_seq d := by
    nlinarith only [hQ,mul_nonneg (mul_nonneg hSc.le hβ.le) zero_le_one,
      mul_nonneg (show 0 ≤ l+1 by positivity) (sq_nonneg β)]
  have hDelta : Q_seq d - Q_seq c ≤ (21/4)*K := by
    have h1 := mul_le_mul hSle hβle hβ.le hl.le
    have h2 := mul_le_mul (show l+1 ≤ (5/4)*l by linarith only [hK,hℓ])
      (pow_le_pow_left₀ hβ.le hβle 2) (sq_nonneg _) (by positivity)
    have hsq := mul_le_mul_of_nonneg_left hsmall hk.le
    rw [← hxl] at hsq
    nlinarith only [hQ,hdef,h1,h2,hsq,hxl,hE.le]
  have h14 : Q_seq d - Q_seq c ≤ 14*x*Q_seq d := by
    nlinarith only [hDelta,mul_le_mul_of_nonneg_left (hHlo.trans hHq) hx.le,hxl]
  have h4 : Q_seq c * W/8 ≤ 4*x*Q_seq d*E := by
    have hQc : 0 ≤ Q_seq c := by linarith only [hl,hQlo]
    have hQc2 : Q_seq c ≤ 2 * Q_seq d := by linarith only [hHlo,hHq,hQle,hdef,hE2,hsmall,hK,hℓ]
    have hw' : W ≤ 16*x*E := by nlinarith only [hW,mul_le_mul_of_nonneg_left hE1 hx.le,sq_nonneg x]
    have hpos : 0 ≤ 16*x*E := by positivity
    have hh := mul_le_mul_of_nonneg_left hw' hQc
    nlinarith only [hh,mul_le_mul_of_nonneg_right hQc2 hpos]
  have hcoeff : P_cd c d ^ 2 = max (A_seq c*Q_seq d) (Q_seq c*A_seq d) := by
    apply mul_right_cancel₀ (pow_pos hQd (D-2)).ne'
    rw [max_mul_of_nonneg _ _ (pow_nonneg hQd.le _)]
    change max (K1 D c d) (K2 D c d) = K3 D c d at hsat
    unfold K1 K2 K3 at hsat
    rw [show D-1 = D-2+1 by omega, pow_succ (Q_seq d), ← mul_assoc, mul_right_comm (A_seq c)] at hsat
    exact hsat.symm
  change P_cd c d^2 / Q_seq d - A_seq c ≤ (18*K/l)*E
  rw [sub_le_iff_le_add, div_le_iff₀ hQd, hcoeff,max_le_iff]
  have h18 : 18*K/l = 18*x := by dsimp [x]; ring
  rw [h18]
  constructor
  · nlinarith only [mul_nonneg (mul_nonneg hx.le hE.le) hQd.le]
  · have henergy : E - W/8 ≤ Q_seq d - A_seq d := by
      dsimp only [W]
      nlinarith only [hQ,hAd,mul_nonneg hEnds hβ.le,sq_nonneg β]
    have hh := mul_le_mul_of_nonneg_left henergy (show 0 ≤ Q_seq c by linarith only [hQlo,hl])
    have h := mul_le_mul_of_nonneg_right h14 hE.le
    have hAc : A_seq c = Q_seq c - E := by dsimp [E]; ring
    rw [hAc]
    nlinarith only [hh,h,h4]

/-- Exact scalar factorization of the threshold into the longitudinal penalty
and the transverse reciprocal mean. -/
theorem gapThreshold_factor {D ℓ : ℕ} (hD : 2 ≤ D) (c : Fin ℓ → ℝ) (d : Fin (ℓ+1) → ℝ)
    (hl : (0 : ℝ) < ℓ) (hc : 0 < S_seq c) (hs : 0 < S_seq d) (hd : 0 < Q_seq d) :
    gapThreshold D c d = ((ℓ : ℝ) * (Q_seq c + P_cd c d ^ 2 / Q_seq d - 2*A_seq c) / S_seq c ^ 2) *
      ((((ℓ : ℝ)+1)*Q_seq d)/S_seq d ^ 2) ^ (D-1) := by
  let m := D-2
  have hpow : D-1 = m+1 := by dsimp [m]; omega
  unfold gapThreshold K0 K1 K3 K4
  rw [hpow, pow_mul]
  change _ = _
  simp only [pow_succ (Q_seq d) m, pow_succ (((ℓ : ℝ) + 1) * Q_seq d / S_seq d ^ 2) m,
    div_pow, mul_pow]
  field_simp
  simp only [pow_succ _ m]
  ring

/-- **Theorem 2A, threshold.** With `K = D + 5` and side at least `4 K`,
the tuned Helmholtz product weights attain an explicit bound linear to leading
order in dimension. -/
theorem helmholtz_threshold_upper_bound {D ℓ : ℕ} (hD : 2 ≤ D) (hℓ : 4 * (D+5) ≤ ℓ) :
    let K := (D : ℝ) + 5
    let l := (ℓ : ℝ)
    let c := helmholtzWeight ℓ (helmholtzRatio ℓ K)
    let d := transverseWeight c (knabeShift c)
    gapThreshold D c d ≤ (Real.exp 1 / 2) * (K ^ 3 / (K-2)^2) / l^2 *
      (1 + 18*K/l) * Real.exp (((D-1 : ℕ) : ℝ)/l) := by
  intro K l c d
  let E := Q_seq c - A_seq c
  let R := 1+1/K
  let T := 1+1/l
  let m := D-1
  have hK : 7 ≤ K := by dsimp only [K]; exact_mod_cast (show 7 ≤ D+5 by omega)
  have hk : 0 < K := by linarith
  have hlK : 4*K ≤ l := by dsimp only [K,l]; exact_mod_cast hℓ
  have hl : 0 < l := by linarith
  have hlN : 0 < ℓ := Nat.cast_pos.mp hl
  have hR : 0 < R := by positivity
  have hT : 0 < T := by positivity
  obtain ⟨hr,hr1⟩ := helmholtzRatio_mem hl hk
  have hc := helmholtzWeight_posSymmUnimodal ℓ hr hr1
  obtain ⟨hβ,_,_,hex⟩ := helmholtz_shift_estimates hD hK hlK
  have hd := (transverseWeight_posSymmUnimodal hlN hc hβ.le).pos
  have hSc : 0 < S_seq c := S_pos_of_pos hlN hc.pos
  have hSd : 0 < S_seq d := S_pos_of_pos (Nat.succ_pos _) hd
  have hQd : 0 < Q_seq d := Q_pos_of_pos (Nat.succ_pos _) hd
  have hE := Q_sub_A_nonneg c
  change 0 ≤ E at hE
  obtain ⟨hs,_,_,_,_,he,_,_⟩ := helmholtzWeight_box_estimates hK hlK
  change l * (1 - 2/K) ≤ S_seq c at hs
  change E ≤ K/(2*l) at he
  change P_cd c d ^ 2 / Q_seq d - A_seq c ≤ 18*K/l*E at hex
  have hterm : Q_seq c + P_cd c d^2 / Q_seq d - 2*A_seq c ≤ (1+18*K/l)*E := by
    dsimp only [E] at hex ⊢; linarith only [hex]
  have hratio := helmholtzWeight_mean_ratio hK hlK
  change l * Q_seq c ≤ R * S_seq c ^ 2 at hratio
  have hTd : (l+1)*Q_seq d / S_seq d ^ 2 ≤ R*T := by
    rw [div_le_iff₀ (sq_pos_of_pos hSd)]
    apply le_of_mul_le_mul_right (a := S_seq c ^ 2) _ (sq_pos_of_pos hSc)
    have hann := transverseWeight_mean_sq_ge hSc.le hβ.le
    have hTl : T * l = l+1 := by dsimp [T]; field_simp
    calc
      _ = (l+1) * (S_seq c^2 * Q_seq d) := by ring
      _ ≤ (l+1) * (S_seq d^2 * Q_seq c) := by gcongr
      _ = (T * S_seq d^2) * (l * Q_seq c) := by rw [← hTl]; ring
      _ ≤ (T * S_seq d^2) * (R * S_seq c^2) := by gcongr
      _ = _ := by ring
  have hpar : l * E / S_seq c^2 ≤ K^3 / (2 * (K-2)^2 * l^2) := by
    have hK2 : 0 < K-2 := by linarith
    have hsid : 1-2/K = (K-2)/K := by field_simp
    rw [hsid] at hs
    calc
      l * E / S_seq c^2 ≤ l * (K/(2*l)) / (l*((K-2)/K))^2 := by
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left he hl.le) (by positivity)
        exact pow_le_pow_left₀ (by positivity) hs 2
      _ = _ := by field_simp
  have he1 : R^m ≤ Real.exp 1 := by
    have hmk : (m : ℝ) ≤ K := by
      dsimp only [m,K]; exact_mod_cast (show D-1 ≤ D+5 by omega)
    have hbase : R ≤ Real.exp (1/K) := by dsimp [R]; linarith [Real.add_one_le_exp (1/K)]
    refine (pow_le_pow_left₀ hR.le hbase m).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_one_div,div_le_one hk]; exact hmk
  have he2 : T^m ≤ Real.exp ((m:ℝ)/l) := by
    have hbase : T ≤ Real.exp (1/l) := by dsimp [T]; linarith [Real.add_one_le_exp (1/l)]
    simpa only [← Real.exp_nat_mul, mul_one_div] using pow_le_pow_left₀ hT.le hbase m
  have hpow : (((l+1)*Q_seq d)/S_seq d^2)^m ≤ Real.exp 1 * Real.exp ((m:ℝ)/l) := by
    exact (pow_le_pow_left₀ (by positivity) hTd m).trans
      ((mul_pow R T m).le.trans (mul_le_mul he1 he2 (pow_nonneg hT.le _) (Real.exp_pos _).le))
  rw [gapThreshold_factor hD c d hl hSc hSd hQd]
  calc
    _ ≤ ((1+18*K/l) * (l*E/S_seq c^2)) * (((l+1)*Q_seq d)/S_seq d^2)^m := by
      rw [show (1+18*K/l) * (l*E/S_seq c^2) = l*((1+18*K/l)*E)/S_seq c^2 by ring]
      gcongr
    _ ≤ ((1+18*K/l) * (K^3 / (2*(K-2)^2*l^2))) * (Real.exp 1 * Real.exp ((m:ℝ)/l)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpar (by positivity)) hpow (by positivity) (by positivity)
    _ = _ := by dsimp only [m]; simp only [div_eq_mul_inv,mul_inv_rev]; ring

/-- **Theorem 2A.** The same explicit transverse shift certifies admissibility,
the threshold upper bound and the prefactor lower bound. -/
theorem helmholtz_product_bounds {D ℓ : ℕ} (hD : 2 ≤ D) (hℓ : 4 * (D+5) ≤ ℓ) :
    let K := (D : ℝ) + 5
    let l := (ℓ : ℝ)
    let c := helmholtzWeight ℓ (helmholtzRatio ℓ K)
    let d := transverseWeight c (knabeShift c)
    PosSymmUnimodal ℓ c ∧ PosSymmUnimodal (ℓ+1) d ∧ max (K1 D c d) (K2 D c d) = K3 D c d ∧
    gapThreshold D c d ≤ (Real.exp 1 / 2) * (K^3/(K-2)^2) / l^2 *
      (1+18*K/l) * Real.exp (((D-1 : ℕ) : ℝ)/l) ∧
    Real.exp (-1) * Real.exp (-((D-1 : ℕ) : ℝ)/l) ≤ gapPrefactor D c d := by
  have hk : (7 : ℝ) ≤ D+5 := by exact_mod_cast (show 7 ≤ D+5 by omega)
  have hl : 4*((D : ℝ)+5) ≤ ℓ := by exact_mod_cast hℓ
  have hlN : 0 < ℓ := by omega
  have hpos : 0 < (ℓ : ℝ) := by exact_mod_cast hlN
  obtain ⟨hr,hr1⟩ := helmholtzRatio_mem hpos (by positivity : (0 : ℝ) < D+5)
  obtain ⟨hb,_,hK,_⟩ := helmholtz_shift_estimates hD hk hl
  have hc := helmholtzWeight_posSymmUnimodal ℓ hr hr1
  exact ⟨hc,transverseWeight_posSymmUnimodal hlN hc hb.le,hK,helmholtz_threshold_upper_bound hD hℓ,
    helmholtz_prefactor_exp_bound hD hℓ hb.le⟩

/-- A single finite-box prefactor lower bound for every allowed dimension and box size. -/
theorem helmholtz_prefactor_uniform {D ℓ : ℕ} (hD : 2 ≤ D) (hℓ : 4*(D+5) ≤ ℓ) :
    let c := helmholtzWeight ℓ (helmholtzRatio ℓ ((D:ℝ)+5))
    Real.exp (-(5/4)) ≤ gapPrefactor D c (transverseWeight c (knabeShift c)) := by
  have h := (helmholtz_product_bounds hD hℓ).2.2.2.2
  apply le_trans _ h
  rw [← Real.exp_add,Real.exp_le_exp]
  have hl : 0 < (ℓ:ℝ) := by exact_mod_cast (show 0<ℓ by omega)
  have h4 : 4*(((D-1:ℕ):ℝ)) ≤ ℓ := by exact_mod_cast (show 4*(D-1) ≤ ℓ by omega)
  have hq : ((D-1:ℕ):ℝ)/ℓ ≤ 1/4 := (div_le_iff₀ hl).mpr (by linarith)
  rw [neg_div]
  linarith


end

end SpectralGapDiscovery
