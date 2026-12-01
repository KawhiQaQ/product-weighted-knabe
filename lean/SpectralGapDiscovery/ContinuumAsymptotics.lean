import SpectralGapDiscovery.HelmholtzWeights
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic

/-!
# Continuum limits and optimal high-dimensional threshold

The explicit admissible Helmholtz family converges to the continuum profile
functional at each fixed dimension. A single trial parameter improves the
Lemm–Xiang coefficient for every dimension at least two. Taking box size
first, the optimal threshold coefficient per dimension tends to `exp 1 / 2`.
-/

namespace SpectralGapDiscovery

open Filter Topology

/-- At each fixed positive dimension the rational lower coefficient divided by
the dimension equals one half of `(1 + 1/D)^(D+1)`. -/
theorem productDimensionLowerCoeff_div {D : ℕ} (hD : 0 < D) :
    productDimensionLowerCoeff D / D = (1 + 1 / (D : ℝ)) ^ (D + 1) / 2 := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  rw [show 1 + 1 / (D : ℝ) = ((D : ℝ) + 1) / D by field_simp]
  unfold productDimensionLowerCoeff
  rw [div_pow, div_pow]
  field_simp

/-- The fixed-dimensional lower coefficient is strictly larger than `e D / 2`. -/
theorem linear_lt_productDimensionLowerCoeff {D : ℕ} (hD : 0 < D) :
    Real.exp 1 / 2 * D < productDimensionLowerCoeff D := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hn : (0 : ℝ) < D + 1 := by positivity
  let k := (D : ℝ) / (D + 1)
  have hk : 0 < k := by positivity
  have ht : k < Real.exp (-(1 / ((D : ℝ) + 1))) := by
    have h := Real.one_sub_lt_exp_neg (ne_of_gt (one_div_pos.mpr hn))
    rwa [show 1 - 1 / ((D : ℝ) + 1) = k by dsimp [k]; field_simp; ring] at h
  have hp := pow_lt_pow_left₀ ht hk.le (Nat.succ_ne_zero D)
  rw [← Real.exp_nat_mul, Nat.cast_add_one,
    show ((D : ℝ) + 1) * -(1 / (D + 1 : ℝ)) = -1 by field_simp,
    Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 1)] at hp
  change _ < (D : ℝ) / (2 * k ^ (D + 1))
  rw [lt_div_iff₀ (by positivity)]
  calc
    _ = (k ^ (D + 1) * Real.exp 1) * D := by ring
    _ < 1 * (D : ℝ) := mul_lt_mul_of_pos_right hp hd
    _ = _ := one_mul _

/-- Strictness persists when comparing with the actual infimum over weights. -/
theorem linear_lt_product_threshold_liminf {D : ℕ} (hD : 2 ≤ D) :
    ((Real.exp 1 / 2 * D : ℝ) : EReal) < liminf (optimalScaledProductThreshold D) atTop :=
  (EReal.coe_lt_coe_iff.mpr (linear_lt_productDimensionLowerCoeff (by omega))).trans_le
    (product_threshold_liminf_fixed_dimension hD)

/-- High-dimensional limit of the explicit lower coefficient per dimension. -/
theorem tendsto_productDimensionLowerCoeff_div :
    Tendsto (fun D : ℕ => productDimensionLowerCoeff D / D) atTop (𝓝 (Real.exp 1 / 2)) := by
  have hbase := Real.tendsto_one_add_div_pow_exp 1
  have hcor := tendsto_const_nhds (x := (1 : ℝ)) |>.add
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h := (hbase.mul hcor).div_const 2
  simp only [add_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with D hD
  rw [productDimensionLowerCoeff_div hD, pow_succ]



/-- Leading box-size coefficient of the explicit upper estimate. -/
noncomputable def productDimensionUpperCoeff (D : ℕ) : ℝ :=
  Real.exp 1 / 2 * (((D : ℝ)+5)^3 / ((D : ℝ)+3)^2)

/-- The optimization problem with both coefficient constraints and the
positive symmetric unimodal weights required by the operator criterion. -/
noncomputable def admissibleScaledProductThreshold (D ℓ : ℕ) : EReal :=
  sInf {z | ∃ (c : Fin ℓ → ℝ) (d : Fin (ℓ+1) → ℝ),
    PosSymmUnimodal ℓ c ∧ PosSymmUnimodal (ℓ+1) d ∧ max (K1 D c d) (K2 D c d) ≤ K3 D c d ∧
    z = (((ℓ : ℝ)^2 * gapThreshold D c d : ℝ) : EReal)}

theorem optimalScaled_le_admissible (D ℓ : ℕ) :
    optimalScaledProductThreshold D ℓ ≤ admissibleScaledProductThreshold D ℓ := by
  apply le_sInf
  rintro z ⟨c,d,hc,hd,hK,rfl⟩
  exact sInf_le ⟨c,d,hc.pos,hd.pos,(le_max_left _ _).trans hK,rfl⟩

/-- The coefficient from Theorem 2A bounds even the upper limit over box sizes
after optimizing over the admissible weights in each individual box. -/
theorem admissible_threshold_limsup_upper_bound {D : ℕ} (hD : 2 ≤ D) :
    limsup (admissibleScaledProductThreshold D) atTop ≤ (productDimensionUpperCoeff D : EReal) := by
  let K := (D : ℝ)+5
  let f := fun ℓ : ℕ => productDimensionUpperCoeff D * (1 + 18*K/(ℓ : ℝ)) *
    Real.exp (((D-1 : ℕ) : ℝ)/ℓ)
  have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have he := Real.continuous_exp.continuousAt.tendsto.comp (h.const_mul ((D-1 : ℕ) : ℝ))
  have ht := ((tendsto_const_nhds (x := productDimensionUpperCoeff D)).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add (h.const_mul (18*K)))).mul he
  have hf : Tendsto f atTop (𝓝 (productDimensionUpperCoeff D)) := by
    simpa only [f, mul_one_div, mul_zero, add_zero, Real.exp_zero, mul_one, Function.comp_apply] using ht
  have hcoe : Tendsto (fun ℓ => (f ℓ : EReal)) atTop (𝓝 (productDimensionUpperCoeff D : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hf
  rw [← hcoe.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop (4*(D+5))] with ℓ hℓ
  let c := helmholtzWeight ℓ (helmholtzRatio ℓ K)
  let d := transverseWeight c (knabeShift c)
  obtain ⟨hc,hd,hK,hb,_⟩ := helmholtz_product_bounds hD hℓ
  have hi : admissibleScaledProductThreshold D ℓ ≤ (((ℓ : ℝ)^2 * gapThreshold D c d : ℝ) : EReal) :=
    sInf_le ⟨c,d,hc,hd,hK.le,rfl⟩
  apply hi.trans
  apply EReal.coe_le_coe_iff.mpr
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hstep := mul_le_mul_of_nonneg_left hb (sq_nonneg (ℓ : ℝ))
  refine hstep.trans_eq ?_
  dsimp [f, productDimensionUpperCoeff,K]
  rw [show (D : ℝ)+5-2 = D+3 by ring]
  field_simp

theorem product_threshold_limsup_upper_bound {D : ℕ} (hD : 2 ≤ D) :
    limsup (optimalScaledProductThreshold D) atTop ≤ (productDimensionUpperCoeff D : EReal) :=
  (limsup_le_limsup (Eventually.of_forall (optimalScaled_le_admissible D))).trans
    (admissible_threshold_limsup_upper_bound hD)

/-- The leading upper coefficient per dimension tends to `e/2`. -/
theorem tendsto_productDimensionUpperCoeff_div :
    Tendsto (fun D : ℕ => productDimensionUpperCoeff D / D) atTop (𝓝 (Real.exp 1 / 2)) := by
  have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h5 := (tendsto_const_nhds (x := (1 : ℝ))).add (h.const_mul 5)
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).add (h.const_mul 3)
  have ht := (((h5.pow 3).div (h3.pow 2) (by simp)).const_mul (Real.exp 1 / 2))
  simp only [mul_zero,add_zero,one_pow,div_one,mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with D hD
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  change Real.exp 1 / 2 * ((1+5*(1/(D : ℝ)))^3 / (1+3*(1/(D : ℝ)))^2) = _
  unfold productDimensionUpperCoeff
  have h3eq : 1+3*(1/(D : ℝ)) = (D+3)/D := by field_simp
  have h5eq : 1+5*(1/(D : ℝ)) = (D+5)/D := by field_simp
  rw [h3eq,h5eq]; field_simp

/-- Normalize the optimal box threshold by dimension after taking the box-size
lower limit. Theorems 2A and 3B determine its exact high-dimensional limit. -/
theorem optimal_product_high_dimension_limit :
    Tendsto (fun D : ℕ => liminf (optimalScaledProductThreshold D) atTop / (D : EReal))
      atTop (𝓝 ((Real.exp 1 / 2 : ℝ) : EReal)) := by
  have hup : Tendsto (fun D : ℕ => ((productDimensionUpperCoeff D / D : ℝ) : EReal))
      atTop (𝓝 ((Real.exp 1 / 2 : ℝ) : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp tendsto_productDimensionUpperCoeff_div
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · filter_upwards [eventually_ge_atTop 2] with D hD
    have hd : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    have hh := EReal.div_le_div_right_of_nonneg (c := (D : EReal)) (by positivity)
      (product_threshold_liminf_lower_bound hD)
    rw [← EReal.coe_coe_eq_natCast D, ← EReal.coe_div, mul_div_cancel_right₀ _ hd.ne'] at hh
    exact hh
  · filter_upwards [eventually_ge_atTop 2] with D hD
    have hh := (liminf_le_limsup (u := optimalScaledProductThreshold D) (f := atTop)).trans
      (product_threshold_limsup_upper_bound hD)
    simpa only [EReal.coe_div, EReal.coe_coe_eq_natCast] using
      EReal.div_le_div_right_of_nonneg (c := (D : EReal)) (by positivity) hh

/-- The exact high-dimensional coefficient for the fully admissible weight class,
even when the inner box-size limit is taken as an upper limit. -/
theorem admissible_product_high_dimension_limit :
    Tendsto (fun D : ℕ => limsup (admissibleScaledProductThreshold D) atTop / (D : EReal))
      atTop (𝓝 ((Real.exp 1 / 2 : ℝ) : EReal)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' optimal_product_high_dimension_limit
    (continuous_coe_real_ereal.continuousAt.tendsto.comp tendsto_productDimensionUpperCoeff_div)
  · filter_upwards with D
    apply EReal.div_le_div_right_of_nonneg (by positivity)
    exact (liminf_le_liminf (Eventually.of_forall (optimalScaled_le_admissible D))).trans liminf_le_limsup
  · filter_upwards [eventually_ge_atTop 2] with D hD
    simpa only [Function.comp_apply, EReal.coe_div, EReal.coe_coe_eq_natCast] using
      EReal.div_le_div_right_of_nonneg (c := (D : EReal)) (by positivity)
        (admissible_threshold_limsup_upper_bound hD)

/-- The same coefficient is obtained with a box-size lower limit in the fully
admissible class. The inner filter ranges over integer box sizes at fixed dimension. -/
theorem admissible_product_high_dimension_liminf :
    Tendsto (fun D : ℕ => liminf (admissibleScaledProductThreshold D) atTop / (D : EReal))
      atTop (𝓝 ((Real.exp 1 / 2 : ℝ) : EReal)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' optimal_product_high_dimension_limit
    admissible_product_high_dimension_limit
  · filter_upwards with D
    exact EReal.div_le_div_right_of_nonneg (by positivity)
      (liminf_le_liminf (Eventually.of_forall (optimalScaled_le_admissible D)))
  · filter_upwards with D
    exact EReal.div_le_div_right_of_nonneg (by positivity) liminf_le_limsup

/-- From dimension ten onward, the uniform finite-box construction alone gives
a strictly smaller leading constant than the Lemm–Xiang bound. -/
theorem product_upper_coeff_lt_lemm_xiang {D : ℕ} (hD : 10 ≤ D) :
    productDimensionUpperCoeff D < 5 * (6/5 : ℝ)^D := by
  induction D, hD using Nat.le_induction with
  | base =>
    unfold productDimensionUpperCoeff
    norm_num
    have h : Real.exp 1 < (2.72 : ℝ) := by dyadic_interval [prec := 14]
    linarith only [h]
  | succ D hD ih =>
    have hd : (10 : ℝ) ≤ D := by exact_mod_cast hD
    have hstep : productDimensionUpperCoeff (D+1) ≤ productDimensionUpperCoeff D * (6/5) := by
      unfold productDimensionUpperCoeff
      push_cast
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      field_simp
      let t := (D : ℝ) - 10
      have ht : 0 ≤ t := sub_nonneg.mpr hd
      rw [show (D : ℝ) = t+10 by dsimp [t]; ring]
      nlinarith only [ht, sq_nonneg t, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5]
    rw [pow_succ, ← mul_assoc]
    exact hstep.trans_lt (mul_lt_mul_of_pos_right ih (by norm_num))

theorem admissible_threshold_lt_lemm_xiang_of_ten_le {D : ℕ} (hD : 10 ≤ D) :
    limsup (admissibleScaledProductThreshold D) atTop < ((5 * (6/5 : ℝ)^D : ℝ) : EReal) :=
  (admissible_threshold_limsup_upper_bound (by omega)).trans_lt
    (EReal.coe_lt_coe_iff.mpr (product_upper_coeff_lt_lemm_xiang hD))

/-- Continuum trial coefficient for the Helmholtz profile of parameter `a`. -/
noncomputable def continuumPhi (D : ℕ) (a : ℝ) : ℝ :=
  let I₁ := 1 - Real.tanh a / a
  let I₂ := 1 - 3 * Real.tanh a / (2 * a) + 1 / (2 * Real.cosh a ^ 2)
  let J := 2 * a * Real.tanh a - 2 * a ^ 2 / Real.cosh a ^ 2
  J / (2 * I₂) * (I₂ / I₁ ^ 2) ^ D

/-- Clear the hyperbolic denominators so that rational interval arithmetic can
certify trial values using only sums, products, powers, and exponentials. -/
private theorem continuumPhi_fraction (D : ℕ) {a : ℝ} (ha : 0 < a) :
    let u := Real.exp a + Real.exp (-a)
    let v := Real.exp a - Real.exp (-a)
    let U := a * u - v
    let V := 2 * a * u ^ 2 - 3 * v * u + 4 * a
    let W := a * v * u - 4 * a ^ 2
    U ≠ 0 → V ≠ 0 → continuumPhi D a =
      (2 * a * W) * (a * V) ^ D / (V * (2 * U ^ 2) ^ D) := by
  intro u v U V W hU hV
  have hu : 0 < u := by dsimp [u]; positivity
  have ht : Real.tanh a = v / u := Real.tanh_eq a
  have hh : Real.cosh a = u / 2 := Real.cosh_eq a
  have h1 : 1 - Real.tanh a / a = U / (a * u) := by
    rw [ht]; dsimp [U]; field_simp
  have h2 : 1 - 3 * Real.tanh a / (2 * a) + 1 / (2 * Real.cosh a ^ 2) = V / (2 * a * u ^ 2) := by
    rw [ht, hh]; dsimp [V]; field_simp; ring
  have hj : 2 * a * Real.tanh a - 2 * a ^ 2 / Real.cosh a ^ 2 = 2 * W / u ^ 2 := by
    rw [ht, hh]; dsimp [W]; field_simp; ring
  simp only [continuumPhi, h1, h2, hj]
  rw [show (2 * W / u ^ 2) / (2 * (V / (2 * a * u ^ 2))) = 2 * a * W / V by
        field_simp, show V / (2 * a * u ^ 2) / (U / (a * u)) ^ 2 = (a * V) / (2 * U ^ 2) by
        field_simp, div_pow, div_mul_div_comm]

/-- Certified values at rational trial parameters in dimensions two and three. -/
theorem continuumPhi_two_trial :
    7.12130 < continuumPhi 2 1.606 ∧ continuumPhi 2 1.606 < 7.12132 := by
  rw [continuumPhi_fraction 2 (by norm_num : (0 : ℝ) < 1.606)]
  · rw [lt_div_iff₀ (by dyadic_interval [prec := 40]), div_lt_iff₀ (by dyadic_interval [prec := 40])]
    constructor <;> dyadic_interval [prec := 40]
  all_goals apply ne_of_gt; dyadic_interval [prec := 40]

theorem continuumPhi_three_trial :
    8.29272 < continuumPhi 3 2.32 ∧ continuumPhi 3 2.32 < 8.29274 := by
  rw [continuumPhi_fraction 3 (by norm_num : (0 : ℝ) < 2.32)]
  · rw [lt_div_iff₀ (by dyadic_interval [prec := 40]), div_lt_iff₀ (by dyadic_interval [prec := 40])]
    constructor <;> dyadic_interval [prec := 40]
  all_goals apply ne_of_gt; dyadic_interval [prec := 40]


/-! ### Continuum limit of the explicit weights -/

noncomputable section

/-- First two moments and half the Dirichlet integral of the continuum profile. -/
private def profileMean (a : ℝ) := 1 - Real.tanh a / a
private def profileSqMean (a : ℝ) := 1 - 3*Real.tanh a/(2*a) + 1/(2*Real.cosh a^2)
private def profileEnergy (a : ℝ) := a*Real.tanh a - a^2/Real.cosh a^2

/-- The normalized geometric sums have removable singularities at inverse
box size zero. Here `p` is the overlap of the two boundary layers. -/
private def geomFirst (K t p : ℝ) := 2/K * (1-(1+K*t)*p)/(1+p)
private def geomSecond (K t p : ℝ) :=
  (2/(K*(2+K*t))*(1-((1+K*t)*p)^2)+2*p)/(1+p)^2

private lemma geometric_rescaling {ℓ : ℕ} {K : ℝ} (hℓ : 0 < ℓ) (hK : 0 < K) :
    let l := (ℓ : ℝ)
    let r := helmholtzRatio ℓ K
    let p := r^(ℓ+1)
    let g := boundaryLayer ℓ r
    S_seq g/l = geomFirst K (1/l) p ∧ Q_seq g/l = geomSecond K (1/l) p := by
  intro l r p g
  have hl : 0 < l := Nat.cast_pos.mpr hℓ
  obtain ⟨hr,h1⟩ : 0 < r ∧ r < 1 := ⟨div_pos hl (by positivity),
    (div_lt_one (by positivity)).mpr (by linarith)⟩
  have hp : (1+K*(1/l))*p = r^ℓ := by
    dsimp only [p]; rw [pow_succ]
    have heq : (1+K*(1/l))*r = 1 := by change (1+K*(1/l))*(l/(l+K)) = 1; field_simp
    linear_combination r^ℓ * heq
  have hden : 0 < 1+p := by dsimp [p]; positivity
  have hg1 : r/(1-r)/l = 1/K := by
    have hs : 1-r = K/(l+K) := by change 1-l/(l+K) = _; field_simp; ring
    rw [hs]; change (l/(l+K))/(K/(l+K))/l = _; field_simp
  have hg2 : 2*r^2/(1-r^2)/l = 2/(K*(2+K*(1/l))) := by
    have hs : 1-r^2 = K*(2*l+K)/(l+K)^2 := by
      change 1-(l/(l+K))^2 = _; field_simp; ring
    rw [hs]; change 2*(l/(l+K))^2/(K*(2*l+K)/(l+K)^2)/l = _; field_simp
  constructor
  · rw [boundaryLayer_sum ℓ hr h1]
    change 2*r*(1-r^ℓ)/((1-r)*(1+p))/l = _
    rw [show 2*r*(1-r^ℓ)/((1-r)*(1+p))/l = 2*(r/(1-r)/l)*(1-r^ℓ)/(1+p) by
      simp only [div_eq_mul_inv,mul_inv_rev]; ring, hg1]
    simp only [geomFirst,hp]; ring
  · rw [boundaryLayer_sq_sum ℓ hr h1, pow_right_comm r 2 ℓ]
    change (2*(r^2*(1-(r^ℓ)^2)/(1-r^2))+2*l*p)/(1+p)^2/l = _
    dsimp only [geomSecond]
    rw [hp, ← hg2]; field_simp

private theorem profile_moment_limits {a : ℝ} (ha : 0 < a) :
    let K := 2*a
    let c := fun ℓ => helmholtzWeight ℓ (helmholtzRatio ℓ K)
    Tendsto (fun ℓ => S_seq (c ℓ)/(ℓ : ℝ)) atTop (𝓝 (profileMean a)) ∧
    Tendsto (fun ℓ => Q_seq (c ℓ)/(ℓ : ℝ)) atTop (𝓝 (profileSqMean a)) ∧
    Tendsto (fun ℓ : ℕ => (ℓ : ℝ)*(Q_seq (c ℓ)-A_seq (c ℓ))) atTop (𝓝 (profileEnergy a)) := by
  intro K c
  have hk : 0 < K := by dsimp [K]; positivity
  let t := fun ℓ : ℕ => 1/(ℓ : ℝ)
  let r := fun ℓ => helmholtzRatio ℓ K
  let p := fun ℓ => r ℓ ^ (ℓ+1)
  let P := Real.exp (-K)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hr : Tendsto r atTop (𝓝 1) := tendsto_natCast_div_add_atTop K
  have hpow := (Real.tendsto_one_add_div_pow_exp K).inv₀ (Real.exp_pos K).ne'
  have hp : Tendsto p atTop (𝓝 P) := by
    have h := hpow.mul hr
    rw [mul_one, ← Real.exp_neg] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
    have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    have heq : (1+K/(ℓ : ℝ))⁻¹ = r ℓ := by dsimp [r,helmholtzRatio]; field_simp
    dsimp [p]; rw [← inv_pow,heq,pow_succ]
  have hp0 : 0 < P := Real.exp_pos _
  have htp := ht.prodMk_nhds hp
  have h1 : Tendsto (fun ℓ => geomFirst K (t ℓ) (p ℓ)) atTop (𝓝 (geomFirst K 0 P)) := by
    apply ContinuousAt.tendsto (f := fun z : ℝ × ℝ => geomFirst K z.1 z.2) (x := (0,P)) ?_ |>.comp htp
    unfold geomFirst; fun_prop (disch := dsimp; positivity)
  have h2 : Tendsto (fun ℓ => geomSecond K (t ℓ) (p ℓ)) atTop (𝓝 (geomSecond K 0 P)) := by
    apply ContinuousAt.tendsto (f := fun z : ℝ × ℝ => geomSecond K z.1 z.2) (x := (0,P)) ?_ |>.comp htp
    unfold geomSecond; fun_prop (disch := dsimp; positivity)
  have hμ : Tendsto (fun ℓ => K^2/(2*(1+K*t ℓ))) atTop (𝓝 (K^2/2)) := by
    have hf : ContinuousAt (fun x : ℝ => K^2/(2*(1+K*x))) 0 := by fun_prop (disch := norm_num)
    simpa only [Function.comp_def,mul_zero,add_zero,mul_one] using hf.tendsto.comp ht
  have hS := (tendsto_const_nhds (x := (1:ℝ))).sub h1
  have hQ := ((tendsto_const_nhds (x := (1:ℝ))).sub (h1.const_mul 2)).add h2
  have hE := hμ.mul (h1.sub h2)
  have hP : P = (Real.exp a)⁻¹^2 := by dsimp [P,K]; rw [Real.exp_neg,two_mul,Real.exp_add, mul_inv_rev,sq]
  have hexp := Real.exp_pos a
  have haE : 0 < Real.exp a ^ 2 + 1 := by positivity
  have hrat : (1-P)/(1+P) = Real.tanh a := by rw [hP,Real.tanh_eq,Real.exp_neg]; field_simp
  have hsech : 2*P/(1+P)^2 = 1/(2*Real.cosh a^2) := by
    rw [hP,Real.cosh_eq,Real.exp_neg]; field_simp
  have hfirst : geomFirst K 0 P = Real.tanh a/a := by
    dsimp only [geomFirst,K]; rw [mul_zero,add_zero,one_mul, mul_div_assoc, hrat]; ring
  have hsecond : geomSecond K 0 P = Real.tanh a/(2*a) + 1/(2*Real.cosh a^2) := by
    dsimp only [geomSecond,K]
    simp only [mul_zero,add_zero,one_mul]
    rw [← hsech,← hrat]; field_simp; ring
  have hlimS : 1 - geomFirst K 0 P = profileMean a := by rw [hfirst]; rfl
  have hlimQ : 1-2*geomFirst K 0 P+geomSecond K 0 P = profileSqMean a := by
    rw [hfirst,hsecond]; unfold profileSqMean; ring
  have hlimE : K^2/2*(geomFirst K 0 P-geomSecond K 0 P) = profileEnergy a := by
    rw [hfirst,hsecond]; dsimp [K,profileEnergy]; field_simp; ring
  rw [hlimS] at hS; rw [hlimQ] at hQ; rw [hlimE] at hE
  have hident : ∀ ℓ : ℕ, 0 < ℓ →
      let s := geomFirst K (t ℓ) (p ℓ)
      let q := geomSecond K (t ℓ) (p ℓ)
      S_seq (c ℓ)/ℓ = 1-s ∧ Q_seq (c ℓ)/ℓ = 1-2*s+q ∧
        (ℓ : ℝ)*(Q_seq (c ℓ)-A_seq (c ℓ)) = K^2/(2*(1+K*t ℓ))*(s-q) := by
    intro ℓ hℓ s q
    have hl : (0:ℝ) < ℓ := Nat.cast_pos.mpr hℓ
    let l := (ℓ:ℝ)
    have hr0 : 0 < r ℓ := div_pos hl (by positivity)
    have hr1 : r ℓ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have ⟨hs,hq⟩ := geometric_rescaling hℓ hk
    have ⟨hsc,hqc⟩ := helmholtzWeight_moments ℓ (r ℓ)
    let g := boundaryLayer ℓ (r ℓ)
    change S_seq g/l = s at hs
    change Q_seq g/l = q at hq
    change S_seq (c ℓ) = l-S_seq g at hsc
    change Q_seq (c ℓ) = l-2*S_seq g+Q_seq g at hqc
    rw [← hs,←hq,hsc,hqc]
    refine ⟨by dsimp [l]; field_simp, by dsimp [l]; field_simp, ?_⟩
    have he := helmholtzWeight_energy (ℓ := ℓ) hr0 hr1
    change 2*(Q_seq (c ℓ)-A_seq (c ℓ)) = (1-r ℓ)^2/r ℓ*(S_seq (c ℓ)-Q_seq (c ℓ)) at he
    have hm : (1-r ℓ)^2 / r ℓ = K^2/(l*(l+K)) := by dsimp [r,helmholtzRatio,l]; field_simp; ring
    rw [hm,hsc,hqc] at he
    calc
      _ = l/2 * (K^2/(l*(l+K))*(l-S_seq g-(l-2*S_seq g+Q_seq g))) := by
        change l*(l-2*S_seq g+Q_seq g-A_seq (c ℓ)) = _
        linarith only [congrArg (l * ·) he]
      _ = _ := by dsimp only [t,l]; field_simp; ring
  exact ⟨hS.congr' ((eventually_gt_atTop 0).mono fun ℓ hℓ => (hident ℓ hℓ).1.symm),
    hQ.congr' ((eventually_gt_atTop 0).mono fun ℓ hℓ => (hident ℓ hℓ).2.1.symm),
    hE.congr' ((eventually_gt_atTop 0).mono fun ℓ hℓ => (hident ℓ hℓ).2.2.symm)⟩

/-- A change of scale in the shift variable preserves the upper root. -/
private def scaledQuadratic (q : ShiftQuadratic) (t : ℝ) : ShiftQuadratic :=
  ⟨q.a*t^2, q.b*t, q.c⟩

private lemma scaledQuadratic_root (q : ShiftQuadratic) {t : ℝ} (ht : 0 < t) :
    q.upperRoot = t * (scaledQuadratic q t).upperRoot := by
  simp only [ShiftQuadratic.upperRoot,scaledQuadratic]
  rw [show (q.b*t)^2 - 4*(q.a*t^2)*q.c = t^2*(q.b^2-4*q.a*q.c) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  by_cases ha : q.a = 0
  · simp [ha]
  · field_simp

private lemma root_tendsto {Q : ℕ → ShiftQuadratic} {A B C : ℝ} (hA : A ≠ 0)
    (ha : Tendsto (fun n => (Q n).a) atTop (𝓝 A))
    (hb : Tendsto (fun n => (Q n).b) atTop (𝓝 B))
    (hc : Tendsto (fun n => (Q n).c) atTop (𝓝 C)) :
    Tendsto (fun n => (Q n).upperRoot) atTop (𝓝 (ShiftQuadratic.mk A B C).upperRoot) := by
  have hd := (hb.pow 2).sub ((ha.const_mul 4).mul hc)
  have h := (hb.neg.add hd.sqrt).div (ha.const_mul 2) (mul_ne_zero (by norm_num) hA)
  simpa only [Pi.div_def,ShiftQuadratic.upperRoot] using h

/-- The endpoint average and the rescaled smoothing loss vanish at fixed `K`. -/
private lemma profile_boundary_limits {K : ℝ} (hk : 0 < K) :
    let c := fun ℓ => helmholtzWeight ℓ (helmholtzRatio ℓ K)
    Tendsto (fun ℓ => midpointEnds (c ℓ)) atTop (𝓝 0) ∧
      Tendsto (fun ℓ : ℕ => (ℓ : ℝ) * (8*((Q_seq (c ℓ)-A_seq (c ℓ)) -
        (midpointOverlap (c ℓ)-A_seq (transverseWeight (c ℓ) 0))))) atTop (𝓝 0) := by
  intro c
  let t := fun ℓ : ℕ => 1/(ℓ : ℝ)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hb := ht.const_mul K
  have hw := (ht.const_mul (2*K^2)).add ((ht.pow 2).const_mul (K^4))
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at hb hw
  have bounds (ℓ : ℕ) (hℓ : 0 < ℓ) :
      let b := midpointEnds (c ℓ)
      let W := 8*((Q_seq (c ℓ)-A_seq (c ℓ)) - (midpointOverlap (c ℓ)-A_seq (transverseWeight (c ℓ) 0)))
      0 ≤ b ∧ b ≤ K*t ℓ ∧ 0 ≤ (ℓ : ℝ)*W ∧ (ℓ : ℝ)*W ≤ 2*K^2*t ℓ+K^4*(t ℓ)^2 := by
    intro b W
    let l := (ℓ:ℝ)
    let r := helmholtzRatio ℓ K
    have hl : 0 < l := Nat.cast_pos.mpr hℓ
    have hr : 0 < r := div_pos hl (by positivity)
    have hr1 : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hs := helmholtzWeight_posSymmUnimodal ℓ hr hr1
    have he : b = c ℓ ⟨0,hℓ⟩ := by
      have hz := cPad_succ (c ℓ) ⟨0,hℓ⟩
      have hlst := cPad_succ (c ℓ) ⟨ℓ-1,by omega⟩
      dsimp only at hz hlst
      rw [show ℓ-1+1 = ℓ by omega] at hlst
      have hsym := hs.symm ⟨0,hℓ⟩
      dsimp only [b,midpointEnds,transverseWeight,Fin.val_zero,Fin.val_last]
      rw [cPad_zero,hz,hlst,cPad_last]
      have hx : c ℓ ⟨ℓ-1,by omega⟩ = c ℓ ⟨0,hℓ⟩ := by simpa using hsym
      rw [hx]; ring
    have hb0 : 0 ≤ b := he ▸ hs.nonneg _
    have hδ : 1-r = K/(l+K) := by dsimp [r,helmholtzRatio,l]; field_simp; ring
    have hble : b ≤ K/l := by
      have he0 : c ℓ ⟨0,hℓ⟩ = (1-r)*(1-r^ℓ)/(1+r^(ℓ+1)) := by
        change 1-(r^1+r^ℓ)/(1+r^(ℓ+1)) = _
        rw [pow_one,pow_succ]; field_simp; ring
      rw [he,he0,mul_div_assoc,hδ]
      have hfrac : (1-r^ℓ)/(1+r^(ℓ+1)) ≤ 1 := (div_le_one (by positivity)).mpr (by
        linarith [pow_nonneg hr.le ℓ,pow_nonneg hr.le (ℓ+1)])
      exact (mul_le_of_le_one_right (by positivity) hfrac).trans
        (div_le_div_of_nonneg_left hk.le hl (by linarith))
    have hW := helmholtzWeight_midpoint_energy hℓ hr hr1
    simp only [transverseWeight_sq_sum,mul_zero,add_zero,zero_pow (by decide : 2≠0)] at hW
    change W = 2*(c ℓ ⟨0,hℓ⟩)^2+((1-r)^2/r)^2*Q_seq (boundaryLayer ℓ r) at hW
    rw [← he] at hW
    have hQ0 : 0 ≤ Q_seq (boundaryLayer ℓ r) := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hQ1 : Q_seq (boundaryLayer ℓ r) ≤ l := by
      calc
        _ ≤ ∑ _i : Fin ℓ, (1:ℝ) := Finset.sum_le_sum fun i _ => by
          have hu : 0 ≤ boundaryLayer ℓ r i := by dsimp [boundaryLayer]; positivity
          have hnon : 0 ≤ 1 - boundaryLayer ℓ r i := hs.nonneg i
          exact pow_le_one₀ hu (by linarith)
        _ = l := by simp [l]
    have hμ : (1-r)^2/r ≤ (K/l)^2 := by
      rw [hδ]; change _/(l/(l+K)) ≤ _
      field_simp
      linarith only [hk]
    have hμq := mul_le_mul (pow_le_pow_left₀ (div_nonneg (sq_nonneg _) hr.le) hμ 2) hQ1 hQ0 (by positivity)
    refine ⟨hb0,by simpa only [t,l,mul_one_div] using hble,?_,?_⟩
    · rw [hW]; positivity
    · have hh : W ≤ 2*(K/l)^2 + ((K/l)^2)^2*l := by linarith only [hW,pow_le_pow_left₀ hb0 hble 2,hμq]
      refine (mul_le_mul_of_nonneg_left hh hl.le).trans_eq ?_
      dsimp [t,l]; field_simp
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    · filter_upwards [eventually_gt_atTop 0] with ℓ hℓ; exact (bounds ℓ hℓ).1
    · filter_upwards [eventually_gt_atTop 0] with ℓ hℓ; exact (bounds ℓ hℓ).2.1
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw
    · filter_upwards [eventually_gt_atTop 0] with ℓ hℓ; exact (bounds ℓ hℓ).2.2.1
    · filter_upwards [eventually_gt_atTop 0] with ℓ hℓ; exact (bounds ℓ hℓ).2.2.2

/-- Quadratic constraints in the scaled shift `ℓ β`. Both have the same
coefficient limits when the box length grows at fixed profile parameter. -/
private lemma shift_coefficients_scaled {ℓ : ℕ} (hℓ : 0 < ℓ) (c : Fin ℓ → ℝ) :
    let l := (ℓ:ℝ)
    let t := 1/l
    let s := S_seq c/l
    let q := Q_seq c/l
    let e := l*(Q_seq c-A_seq c)
    let y := midpointEnds c
    let w := l*(8*((Q_seq c-A_seq c)-(midpointOverlap c-A_seq (transverseWeight c 0))))
    let H := q - t^2*e/2
    scaledQuadratic (longitudinalShiftConstraint c) t =
      ⟨(1+t)*(q-t^2*e)-s^2, -(t*e*s), -(H*e/2)⟩ ∧
    scaledQuadratic (transverseShiftConstraint c) t =
      ⟨q-s^2, t*e*s-q*y, -(q*e/2) - (t*e)^2/4 + q*w/8⟩ := by
  have hl : (0:ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  dsimp [scaledQuadratic,longitudinalShiftConstraint,transverseShiftConstraint,midpointOverlap]
  constructor <;> congr 1 <;> field_simp <;> ring

private lemma profileMean_pos {a : ℝ} (ha : 0 < a) : 0 < profileMean a := by
  have hmono : StrictMonoOn (fun x : ℝ => x * Real.cosh x - Real.sinh x) (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (by fun_prop)
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hd := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
    change 0 < deriv (id * Real.cosh - Real.sinh) x
    rw [hd.deriv]
    simp only [one_mul, id_eq, add_sub_cancel_left]
    exact mul_pos hx (Real.sinh_pos_iff.mpr hx)
  have h := hmono (show 0 ∈ Set.Ici (0:ℝ) by simp) (Set.mem_Ici.mpr ha.le) ha
  simp only [Real.sinh_zero, zero_mul, sub_zero] at h
  unfold profileMean
  rw [sub_pos,div_lt_one ha,Real.tanh_eq_sinh_div_cosh,div_lt_iff₀ (Real.cosh_pos a)]
  linarith only [h]

private lemma profile_positive_data {a : ℝ} (ha : 0 < a) :
    0 < profileSqMean a ∧ 0 < profileEnergy a ∧ 0 < profileSqMean a - (profileMean a)^2 := by
  let c := fun ℓ => helmholtzWeight ℓ (helmholtzRatio ℓ (2*a))
  let s := fun ℓ : ℕ => S_seq (c ℓ) / ℓ
  let q := fun ℓ : ℕ => Q_seq (c ℓ) / ℓ
  let e := fun ℓ : ℕ => (ℓ : ℝ)*(Q_seq (c ℓ)-A_seq (c ℓ))
  let t := fun ℓ : ℕ => 1/(ℓ : ℝ)
  obtain ⟨hs,hq,he⟩ := profile_moment_limits ha
  change Tendsto s atTop _ at hs
  change Tendsto q atTop _ at hq
  change Tendsto e atTop _ at he
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hvar : profileMean a ^ 2 ≤ profileSqMean a := by
    apply le_of_tendsto_of_tendsto (hs.pow 2) hq
    filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
    have hl : (0:ℝ) < ℓ := Nat.cast_pos.mpr hℓ
    dsimp [s,q]; field_simp
    linarith only [S_sq_le_mul_Q (c ℓ)]
  have hqp : 0 < profileSqMean a := (sq_pos_of_pos (profileMean_pos ha)).trans_le hvar
  have h1 := (tendsto_const_nhds (x := (1:ℝ))).add ht
  have hbound := (((h1.const_mul 2).mul he).mul ((h1.mul hq).sub (hs.pow 2)))
  simp only [add_zero,mul_one,one_mul] at hbound
  have hSob : profileSqMean a ^ 2 ≤ 2*profileEnergy a*(profileSqMean a - profileMean a^2) := by
    apply le_of_tendsto_of_tendsto (hq.pow 2) hbound
    filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
    have hl : (0:ℝ) < ℓ := Nat.cast_pos.mpr hℓ
    have hh := discrete_sobolev_variance hℓ (c ℓ)
    dsimp [s,q,e,t]; field_simp
    linarith only [hh]
  have hp := (sq_pos_of_pos hqp).trans_le hSob
  have hepos := pos_of_mul_pos_left hp (sub_nonneg.mpr hvar)
  exact ⟨hqp,by linarith only [hepos],pos_of_mul_pos_right hp hepos.le⟩

private def limitShiftQuadratic (a : ℝ) : ShiftQuadratic :=
  ⟨profileSqMean a - profileMean a^2, 0, -(profileSqMean a * profileEnergy a/2)⟩

/-- At fixed continuum parameter the two constraints converge to the same
quadratic in the rescaled translation, with a positive root. -/
private theorem profile_shift_limits {a : ℝ} (ha : 0 < a) :
    let c := fun ℓ => helmholtzWeight ℓ (helmholtzRatio ℓ (2*a))
    let t := fun ℓ : ℕ => 1/(ℓ : ℝ)
    let q₁ := fun ℓ => scaledQuadratic (longitudinalShiftConstraint (c ℓ)) (t ℓ)
    let q₂ := fun ℓ => scaledQuadratic (transverseShiftConstraint (c ℓ)) (t ℓ)
    let L := limitShiftQuadratic a
    (Tendsto (fun ℓ => (q₁ ℓ).a) atTop (𝓝 L.a) ∧ Tendsto (fun ℓ => (q₁ ℓ).b) atTop (𝓝 L.b) ∧
      Tendsto (fun ℓ => (q₁ ℓ).c) atTop (𝓝 L.c)) ∧
    (Tendsto (fun ℓ => (q₂ ℓ).a) atTop (𝓝 L.a) ∧ Tendsto (fun ℓ => (q₂ ℓ).b) atTop (𝓝 L.b) ∧
      Tendsto (fun ℓ => (q₂ ℓ).c) atTop (𝓝 L.c)) := by
  intro c t q₁ q₂ L
  let s := fun ℓ : ℕ => S_seq (c ℓ)/ℓ
  let q := fun ℓ : ℕ => Q_seq (c ℓ)/ℓ
  let e := fun ℓ : ℕ => (ℓ : ℝ)*(Q_seq (c ℓ)-A_seq (c ℓ))
  obtain ⟨hs,hq,he⟩ := profile_moment_limits ha
  change Tendsto s atTop _ at hs
  change Tendsto q atTop _ at hq
  change Tendsto e atTop _ at he
  obtain ⟨hy,hw⟩ := profile_boundary_limits (show 0 < 2*a by positivity)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hH := hq.sub (((ht.pow 2).mul he).div_const 2)
  have hA1 := (((tendsto_const_nhds (x := (1:ℝ))).add ht).mul (hq.sub ((ht.pow 2).mul he))).sub (hs.pow 2)
  have hB1 := ((ht.mul he).mul hs).neg
  have hC1 := ((hH.mul he).div_const 2).neg
  have hA2 := hq.sub (hs.pow 2)
  have hB2 := ((ht.mul he).mul hs).sub (hq.mul hy)
  have hC2 := ((((hq.mul he).div_const 2).neg).sub (((ht.mul he).pow 2).div_const 4)).add ((hq.mul hw).div_const 8)
  simp only [zero_pow (by decide : 2≠0),zero_mul,mul_zero,zero_div,sub_zero,add_zero,one_mul,neg_zero]
    at hA1 hB1 hC1 hB2 hC2
  refine ⟨⟨hA1.congr' ?_,hB1.congr' ?_,hC1.congr' ?_⟩,hA2.congr' ?_,hB2.congr' ?_,hC2.congr' ?_⟩
  all_goals
    filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
    obtain ⟨h₁,h₂⟩ := shift_coefficients_scaled hℓ (c ℓ)
    first | change _ = (scaledQuadratic (longitudinalShiftConstraint (c ℓ)) _).a; rw [h₁]
          | change _ = (scaledQuadratic (longitudinalShiftConstraint (c ℓ)) _).b; rw [h₁]
          | change _ = (scaledQuadratic (longitudinalShiftConstraint (c ℓ)) _).c; rw [h₁]
          | change _ = (scaledQuadratic (transverseShiftConstraint (c ℓ)) _).a; rw [h₂]
          | change _ = (scaledQuadratic (transverseShiftConstraint (c ℓ)) _).b; rw [h₂]
          | change _ = (scaledQuadratic (transverseShiftConstraint (c ℓ)) _).c; rw [h₂]

/-- Continuum gap prefactor of a fixed Helmholtz profile. -/
def continuumPrefactor (D : ℕ) (a : ℝ) : ℝ :=
  (profileMean a ^ 2 / profileSqMean a)^D

/-- For fixed positive `a` the tuned shift gives admissible weights for all
sufficiently large boxes and its discrete scaled threshold converges to `Φ_D(a)`. -/
theorem helmholtz_continuum_limits {D : ℕ} (hD : 2 ≤ D) {a : ℝ} (ha : 0 < a) :
    let c := fun ℓ => helmholtzWeight ℓ (helmholtzRatio ℓ (2*a))
    let d := fun ℓ => transverseWeight (c ℓ) (knabeShift (c ℓ))
    (∀ᶠ ℓ in atTop, PosSymmUnimodal ℓ (c ℓ) ∧ PosSymmUnimodal (ℓ+1) (d ℓ) ∧
      max (K1 D (c ℓ) (d ℓ)) (K2 D (c ℓ) (d ℓ)) = K3 D (c ℓ) (d ℓ)) ∧
    Tendsto (fun ℓ : ℕ => (ℓ:ℝ)^2 * gapThreshold D (c ℓ) (d ℓ)) atTop (𝓝 (continuumPhi D a)) ∧
    Tendsto (fun ℓ => gapPrefactor D (c ℓ) (d ℓ)) atTop (𝓝 (continuumPrefactor D a)) := by
  intro c d
  let t := fun ℓ : ℕ => 1/(ℓ:ℝ)
  let s := fun ℓ : ℕ => S_seq (c ℓ)/ℓ
  let q := fun ℓ : ℕ => Q_seq (c ℓ)/ℓ
  let e := fun ℓ : ℕ => (ℓ:ℝ)*(Q_seq (c ℓ)-A_seq (c ℓ))
  let Q₁ := fun ℓ => scaledQuadratic (longitudinalShiftConstraint (c ℓ)) (t ℓ)
  let Q₂ := fun ℓ => scaledQuadratic (transverseShiftConstraint (c ℓ)) (t ℓ)
  let L := limitShiftQuadratic a
  let z := fun ℓ => min (Q₁ ℓ).upperRoot (Q₂ ℓ).upperRoot
  let β := fun ℓ => knabeShift (c ℓ)
  obtain ⟨hq0,he0,hv0⟩ := profile_positive_data ha
  have hLa : 0 < L.a := hv0
  have hLc : L.c < 0 := neg_lt_zero.mpr (div_pos (mul_pos hq0 he0) (by norm_num))
  obtain ⟨⟨h1a,h1b,h1c⟩,h2a,h2b,h2c⟩ := profile_shift_limits ha
  have hz : Tendsto z atTop (𝓝 L.upperRoot) := by
    have h1 := root_tendsto (Q := Q₁) hLa.ne' h1a h1b h1c
    have h2 := root_tendsto (Q := Q₂) hLa.ne' h2a h2b h2c
    simpa only [min_self] using h1.min h2
  have hgood : ∀ᶠ ℓ in atTop, 0 < ℓ ∧ 0 < β ℓ ∧ PosSymmUnimodal ℓ (c ℓ) ∧
      PosSymmUnimodal (ℓ+1) (d ℓ) ∧ max (K1 D (c ℓ) (d ℓ)) (K2 D (c ℓ) (d ℓ)) = K3 D (c ℓ) (d ℓ) := by
    filter_upwards [eventually_gt_atTop 0,h1a.eventually_const_lt hLa,h2a.eventually_const_lt hLa,
      h1c.eventually_lt_const hLc,h2c.eventually_lt_const hLc] with ℓ hℓ hA hB hC hF
    have h₁ : 0 < (longitudinalShiftConstraint (c ℓ)).a :=
      pos_of_mul_pos_left hA (sq_nonneg (t ℓ))
    have h₂ : 0 < (transverseShiftConstraint (c ℓ)).a :=
      pos_of_mul_pos_left hB (sq_nonneg (t ℓ))
    have hshift := knabeShift_saturates hD (c ℓ) h₁ hC h₂ hF
    have hl : (0:ℝ) < ℓ := Nat.cast_pos.mpr hℓ
    have hr : 0 < helmholtzRatio ℓ (2*a) := by dsimp [helmholtzRatio]; positivity
    have hr1 : helmholtzRatio ℓ (2*a) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hc := helmholtzWeight_posSymmUnimodal ℓ hr hr1
    exact ⟨hℓ,hshift.1,hc,transverseWeight_posSymmUnimodal hℓ hc hshift.1.le,hshift.2⟩
  refine ⟨hgood.mono (fun _ h => h.2.2), ?_⟩
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hscale (ℓ : ℕ) (hℓ : 0 < ℓ) : β ℓ = t ℓ * z ℓ := by
    have hpos : 0 < t ℓ := one_div_pos.mpr (Nat.cast_pos.mpr hℓ)
    dsimp only [β,knabeShift,z,Q₁,Q₂]
    rw [mul_min_of_nonneg _ _ hpos.le, ← scaledQuadratic_root _ hpos, ← scaledQuadratic_root _ hpos]
  have hβ : Tendsto β atTop (𝓝 0) := by
    have hb := ht.mul hz
    rw [zero_mul] at hb
    exact hb.congr' ((eventually_gt_atTop 0).mono fun ℓ hℓ => (hscale ℓ hℓ).symm)
  obtain ⟨hs,hq,he⟩ := profile_moment_limits ha
  change Tendsto s atTop _ at hs
  change Tendsto q atTop _ at hq
  change Tendsto e atTop _ at he
  let qd := fun ℓ : ℕ => Q_seq (d ℓ)/ℓ
  let sd := fun ℓ : ℕ => S_seq (d ℓ)/ℓ
  have h1t := (tendsto_const_nhds (x := (1:ℝ))).add ht
  have hsd : Tendsto sd atTop (𝓝 (profileMean a)) := by
    have h := hs.add (h1t.mul hβ)
    simp only [mul_zero,add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
    have hl : (0:ℝ) < ℓ := Nat.cast_pos.mpr hℓ
    simp only [sd,s,t,d,transverseWeight_sum,β]; field_simp
  have hqd : Tendsto qd atTop (𝓝 (profileSqMean a)) := by
    have h := ((hq.sub (((ht.pow 2).mul he).div_const 2)).add ((hs.const_mul 2).mul hβ)).add
      (h1t.mul (hβ.pow 2))
    simp only [zero_pow (by decide : 2≠0),zero_mul,zero_div,sub_zero,mul_zero,add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
    have hl : (0:ℝ) < ℓ := Nat.cast_pos.mpr hℓ
    simp only [qd,q,s,t,d,e,transverseWeight_sq_sum,midpointOverlap,β]; field_simp; ring
  constructor
  · let F := fun ℓ => (Q₁ ℓ).eval (z ℓ)
    have hF : Tendsto F atTop (𝓝 0) := by
      have h := ((h1a.mul (hz.pow 2)).add (h1b.mul hz)).add h1c
      have hroot := (L.upperRoot_spec hLa hLc).2.1
      change Tendsto F atTop (𝓝 (L.eval L.upperRoot)) at h
      rwa [hroot] at h
    let m := D-1
    have hlong := (he.sub (hF.div hqd hq0.ne')).div (hs.pow 2) (sq_pos_of_pos (profileMean_pos ha)).ne'
    have htran := ((h1t.mul hqd).div (hsd.pow 2) (sq_pos_of_pos (profileMean_pos ha)).ne').pow m
    have hlim := hlong.mul htran
    simp only [zero_div,sub_zero,add_zero,one_mul] at hlim
    have hPhi : profileEnergy a / profileMean a ^ 2 * (profileSqMean a / profileMean a^2)^m =
        continuumPhi D a := by
      unfold continuumPhi
      change _ = (2*a*Real.tanh a-2*a^2/Real.cosh a^2)/(2*profileSqMean a) * (profileSqMean a/profileMean a^2)^D
      rw [show D = m+1 by dsimp [m]; omega, pow_succ (profileSqMean a / profileMean a^2) m]
      rw [show 2*a*Real.tanh a-2*a^2/Real.cosh a^2 = 2*profileEnergy a by dsimp [profileEnergy]; ring]
      field_simp
    rw [hPhi] at hlim
    refine hlim.congr' ?_
    filter_upwards [hgood] with ℓ hh
    obtain ⟨hℓ,_,hc,hd,_⟩ := hh
    have hl : (0:ℝ) < ℓ := Nat.cast_pos.mpr hℓ
    have hSc := S_pos_of_pos hℓ hc.pos
    have hSd := S_pos_of_pos (Nat.succ_pos _) hd.pos
    have hQd := Q_pos_of_pos (Nat.succ_pos _) hd.pos
    have hFeq : F ℓ = A_seq (c ℓ)*Q_seq (d ℓ)-P_cd (c ℓ) (d ℓ)^2 := by
      have hh := (shiftConstraint_values (c ℓ) (β ℓ)).1
      change _ = A_seq (c ℓ)*Q_seq (d ℓ)-P_cd (c ℓ) (d ℓ)^2 at hh
      rw [← hh, hscale ℓ hℓ]
      dsimp [F,Q₁,scaledQuadratic,ShiftQuadratic.eval]; ring
    change (e ℓ-F ℓ/qd ℓ)/(s ℓ)^2 * (((1+t ℓ)*qd ℓ)/(sd ℓ)^2)^m = _
    rw [gapThreshold_factor hD _ _ hl hSc hSd hQd, hFeq]
    have hnorm : ((1+t ℓ)*qd ℓ)/(sd ℓ)^2 = (((ℓ : ℝ)+1)*Q_seq (d ℓ))/S_seq (d ℓ)^2 := by
      dsimp [t,qd,sd]; field_simp
    rw [hnorm]
    dsimp only [e,qd,s,m]
    field_simp
    ring
  · let p := fun ℓ : ℕ => P_cd (c ℓ) (d ℓ)/ℓ
    have hp : Tendsto p atTop (𝓝 (profileSqMean a)) := by
      have h := (hq.sub (((ht.pow 2).mul he).div_const 2)).add (hs.mul hβ)
      simp only [zero_pow (by decide : 2≠0),zero_mul,zero_div,sub_zero,mul_zero,add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
      have hl : (0:ℝ) < ℓ := Nat.cast_pos.mpr hℓ
      simp only [p,q,e,t,s,d,transverseWeight_overlap,midpointOverlap,β]; field_simp; ring
    let m := D-1
    have hnorm := ((((hs.pow 2).div (hp.pow 2) (pow_ne_zero _ hq0.ne')).mul hqd).mul
      (((hsd.pow 2).div (h1t.mul hqd) (by simpa using hq0.ne')).pow m))
    simp only [add_zero,one_mul] at hnorm
    have hlim : profileMean a^2/profileSqMean a^2*profileSqMean a*
        (profileMean a^2/profileSqMean a)^m = continuumPrefactor D a := by
      rw [continuumPrefactor,show D=m+1 by dsimp [m]; omega,pow_succ' (profileMean a^2/profileSqMean a) m]
      field_simp
    rw [hlim] at hnorm
    refine hnorm.congr' ?_
    filter_upwards [hgood] with ℓ hh
    obtain ⟨hℓ,_,hc,hd,_⟩ := hh
    have hl : (0:ℝ) < ℓ := Nat.cast_pos.mpr hℓ
    have hqd' := Q_pos_of_pos (Nat.succ_pos ℓ) hd.pos
    have hp' : 0 < P_cd (c ℓ) (d ℓ) := Finset.sum_pos (fun i _ => mul_pos (hc.pos i) (hd.pos _))
      ⟨⟨0,hℓ⟩,Finset.mem_univ _⟩
    dsimp only [s,t,p,sd,qd,m,gapPrefactor,K4,K3,Pi.div_apply,Pi.mul_apply]
    rw [show 1+1/(ℓ:ℝ) = (ℓ+1)/ℓ by field_simp, pow_mul,show D-1=(D-2)+1 by omega]
    simp only [div_pow,mul_pow,pow_succ]
    field_simp
    ring

/-- Eventual admissibility and the fixed-dimensional threshold limit. -/
theorem helmholtz_continuum_limit {D : ℕ} (hD : 2 ≤ D) {a : ℝ} (ha : 0 < a) :
    let c := fun ℓ => helmholtzWeight ℓ (helmholtzRatio ℓ (2*a))
    let d := fun ℓ => transverseWeight (c ℓ) (knabeShift (c ℓ))
    (∀ᶠ ℓ in atTop, PosSymmUnimodal ℓ (c ℓ) ∧ PosSymmUnimodal (ℓ+1) (d ℓ) ∧
      max (K1 D (c ℓ) (d ℓ)) (K2 D (c ℓ) (d ℓ)) = K3 D (c ℓ) (d ℓ)) ∧
    Tendsto (fun ℓ : ℕ => (ℓ:ℝ)^2 * gapThreshold D (c ℓ) (d ℓ)) atTop (𝓝 (continuumPhi D a)) :=
  ⟨(helmholtz_continuum_limits hD ha).1,(helmholtz_continuum_limits hD ha).2.1⟩

/-- Each fixed continuum trial yields an upper bound for the optimized
discrete criterion, including the requirement of both Knabe constraints. -/
theorem admissible_threshold_limsup_le_profile {D : ℕ} (hD : 2 ≤ D) {a : ℝ} (ha : 0 < a) :
    limsup (admissibleScaledProductThreshold D) atTop ≤ (continuumPhi D a : EReal) := by
  let c := fun ℓ => helmholtzWeight ℓ (helmholtzRatio ℓ (2*a))
  let d := fun ℓ => transverseWeight (c ℓ) (knabeShift (c ℓ))
  obtain ⟨hadm,hlim⟩ := helmholtz_continuum_limit hD ha
  have hcoe : Tendsto (fun ℓ : ℕ => (((ℓ:ℝ)^2*gapThreshold D (c ℓ) (d ℓ) : ℝ) : EReal)) atTop
      (𝓝 (continuumPhi D a : EReal)) := continuous_coe_real_ereal.continuousAt.tendsto.comp hlim
  rw [← hcoe.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [hadm] with ℓ h
  exact sInf_le ⟨c ℓ, d ℓ, h.1, h.2.1, h.2.2.le, rfl⟩

/-- At this fixed trial parameter the factor for increasing dimension is less
than `6/5`. Together with the dimension-two value this gives strict improvement
over the Lemm–Xiang coefficient in every dimension. -/
private lemma profile_two_trial_ratio : profileSqMean 1.606 / profileMean 1.606 ^ 2 < 6/5 := by
  rw [div_lt_iff₀ (sq_pos_of_pos (profileMean_pos (by norm_num)))]
  simp only [profileMean,profileSqMean,Real.tanh_eq,Real.cosh_eq]
  field_simp
  dyadic_interval [prec := 32]

theorem continuumPhi_lt_lemm_xiang {D : ℕ} (hD : 2 ≤ D) :
    continuumPhi D 1.606 < 5 * (6/5 : ℝ)^D := by
  induction D, hD using Nat.le_induction with
  | base => linarith only [continuumPhi_two_trial.2]
  | succ D hD ih =>
    let ρ := profileSqMean 1.606 / profileMean 1.606 ^ 2
    have hp := (profile_positive_data (by norm_num : (0:ℝ)<1.606)).1
    have hρ : 0 < ρ := div_pos hp (sq_pos_of_pos (profileMean_pos (by norm_num)))
    have hstep : continuumPhi (D+1) 1.606 = continuumPhi D 1.606 * ρ := by
      unfold continuumPhi
      simp only [pow_succ _ D, mul_assoc]; rfl
    rw [hstep,pow_succ,← mul_assoc]
    exact (mul_lt_mul_of_pos_right ih hρ).trans_le
      (mul_le_mul_of_nonneg_left profile_two_trial_ratio.le (by positivity))

theorem admissible_threshold_lt_lemm_xiang {D : ℕ} (hD : 2 ≤ D) :
    limsup (admissibleScaledProductThreshold D) atTop < ((5 * (6/5 : ℝ)^D : ℝ) : EReal) :=
  (admissible_threshold_limsup_le_profile hD (by norm_num : (0:ℝ) < 1.606)).trans_lt
    (EReal.coe_lt_coe_iff.mpr (continuumPhi_lt_lemm_xiang hD))

/-! ### Limits for large profile parameter -/

private theorem profile_large_limits :
    Tendsto profileSqMean atTop (𝓝 1) ∧
    Tendsto (fun a => a*(profileSqMean a-profileMean a^2)) atTop (𝓝 (1/2)) ∧
    Tendsto (fun a => profileEnergy a/a) atTop (𝓝 1) := by
  let z := fun a : ℝ => Real.exp (-a)
  have hz : Tendsto z atTop (𝓝 0) := by simpa [z] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have haz : Tendsto (fun a : ℝ => a*z a) atTop (𝓝 0) := by
    simpa [z] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have ha0 : Tendsto (fun a : ℝ => 1/a) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h1 := (tendsto_const_nhds (x := (1:ℝ))).add (hz.pow 2)
  have ht : Tendsto Real.tanh atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1:ℝ))).sub (hz.pow 2)).div h1 (by norm_num)
    norm_num at h
    refine h.congr fun a => ?_
    dsimp [z]; rw [Real.tanh_eq,Real.exp_neg]; field_simp
  have hcos (a : ℝ) : 1/Real.cosh a^2 = 4*z a^2/(1+z a^2)^2 := by
    dsimp [z]; rw [Real.cosh_eq,Real.exp_neg]; field_simp; ring
  have hav : Tendsto (fun a => a/Real.cosh a^2) atTop (𝓝 0) := by
    have h := (((haz.mul hz).const_mul 4).div (h1.pow 2) (by norm_num))
    norm_num at h
    refine h.congr fun a => ?_
    change 4*(a*z a*z a)/(1+z a^2)^2 = a/Real.cosh a^2
    rw [div_eq_mul_one_div a,hcos]; ring
  have hv := hav.mul ha0
  have hq : Tendsto profileSqMean atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1:ℝ))).sub ((ht.mul ha0).const_mul (3/2))).add (hv.div_const 2)
    norm_num at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
    dsimp [profileSqMean]; field_simp
  refine ⟨hq,?_,?_⟩
  · have h := ((ht.div_const 2).add (hav.div_const 2)).sub ((ht.pow 2).mul ha0)
    norm_num at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
    dsimp [profileSqMean,profileMean]; field_simp; ring
  · have h := ht.sub hav
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
    dsimp [profileEnergy]; field_simp

/-- For the explicit choice K=D+5, the continuum prefactor tends to e⁻¹. -/
theorem continuumPrefactor_high_dimension_limit :
    Tendsto (fun D : ℕ => continuumPrefactor D (((D:ℝ)+5)/2)) atTop (𝓝 (Real.exp (-1))) := by
  let a := fun D : ℕ => ((D:ℝ)+5)/2
  have ha : Tendsto a atTop atTop := (tendsto_natCast_atTop_atTop.atTop_add
    (tendsto_const_nhds (x := (5:ℝ)))).atTop_div_const (by norm_num : (0:ℝ)<2)
  obtain ⟨hq,hv,_⟩ := profile_large_limits
  have hd : Tendsto (fun D : ℕ => (D:ℝ)/a D) atTop (𝓝 2) := by
    have h := (tendsto_const_nhds (x := (2:ℝ))).div ((tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 5)) (by norm_num)
    norm_num at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with D hD
    have hpos := Nat.cast_pos (α := ℝ) |>.mpr hD
    dsimp [a]; field_simp
  have hh := ((hd.neg.mul (hv.comp ha)).div (hq.comp ha) one_ne_zero)
  norm_num at hh
  let g := fun D : ℕ => profileMean (a D)^2/profileSqMean (a D)-1
  have hg : Tendsto (fun D : ℕ => (D:ℝ)*g D) atTop (𝓝 (-1)) := by
    refine hh.congr fun D => ?_
    have hp : 0 < a D := by dsimp [a]; positivity
    have hq' := (profile_positive_data hp).1
    dsimp [g,Function.comp_def]; field_simp; ring
  apply (Real.tendsto_one_add_pow_exp_of_tendsto hg).congr
  intro D; simp [g,a,continuumPrefactor]

/-- Take the box-size limit before the dimension limit of the actual gap prefactor. -/
theorem helmholtz_prefactor_iterated_limit :
    Tendsto (fun D : ℕ => limUnder atTop (fun ℓ : ℕ =>
      let c := helmholtzWeight ℓ (helmholtzRatio ℓ ((D:ℝ)+5))
      gapPrefactor D c (transverseWeight c (knabeShift c)))) atTop (𝓝 (Real.exp (-1))) := by
  refine continuumPrefactor_high_dimension_limit.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with D hD
  let a := ((D:ℝ)+5)/2
  have ha : 0<a := by dsimp [a]; positivity
  have h := (helmholtz_continuum_limits hD ha).2.2.limUnder_eq
  rw [show 2*a=(D:ℝ)+5 by dsimp [a]; ring] at h
  exact h.symm

/-- Sharpness of Theorem 3A. Multiplying its right-hand side by any C<1 fails
for a positive symmetric unimodal weight at arbitrarily large box sizes. -/
theorem discrete_sobolev_variance_sharp {C : ℝ} (hC : C < 1) (ℓ₀ : ℕ) :
    ∃ (ℓ : ℕ) (c : Fin ℓ → ℝ), ℓ₀ ≤ ℓ ∧ 0 < ℓ ∧ PosSymmUnimodal ℓ c ∧
      C * (2*((ℓ:ℝ)+1)*(Q_seq c-A_seq c)*(((ℓ:ℝ)+1)*Q_seq c-S_seq c^2)) < Q_seq c^2 := by
  obtain ⟨hq,hv,he⟩ := profile_large_limits
  have h := (((he.mul hv).const_mul (C*2)).sub (hq.pow 2))
  have hlim : C*2*(1*(1/2:ℝ))-1^2 = C-1 := by ring
  rw [hlim] at h
  obtain ⟨a,ha,hneg⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (h.eventually_lt_const (show C-1<0 by linarith))).exists
  change C*2*(profileEnergy a/a*(a*(profileSqMean a-profileMean a^2)))-profileSqMean a^2<0 at hneg
  have hcont : C*2*(profileEnergy a*(profileSqMean a-profileMean a^2))-profileSqMean a^2<0 := by
    have heq (v : ℝ) : profileEnergy a/a*(a*v)=profileEnergy a*v := by field_simp
    rwa [heq] at hneg
  let c := fun ℓ => helmholtzWeight ℓ (helmholtzRatio ℓ (2*a))
  obtain ⟨hs,hq',he'⟩ := profile_moment_limits ha
  have ht := (tendsto_const_nhds (x := (1:ℝ))).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hd := ((((ht.mul he').mul ((ht.mul hq').sub (hs.pow 2))).const_mul (C*2)).sub (hq'.pow 2))
  simp only [add_zero,one_mul] at hd
  obtain ⟨ℓ,⟨hℓ₀,hℓ⟩,hl⟩ := (((eventually_ge_atTop ℓ₀).and (eventually_gt_atTop 0)).and
    (hd.eventually_lt_const hcont)).exists
  have hlpos := Nat.cast_pos (α := ℝ) |>.mpr hℓ
  have hr : 0 < helmholtzRatio ℓ (2*a) := by unfold helmholtzRatio; positivity
  have hr1 : helmholtzRatio ℓ (2*a) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨ℓ,c ℓ,hℓ₀,hℓ,helmholtzWeight_posSymmUnimodal ℓ hr hr1,?_⟩
  change C*2*((1+1/(ℓ:ℝ))*(ℓ*(Q_seq (c ℓ)-A_seq (c ℓ)))*
    ((1+1/(ℓ:ℝ))*(Q_seq (c ℓ)/ℓ)-(S_seq (c ℓ)/ℓ)^2))-(Q_seq (c ℓ)/ℓ)^2 < 0 at hl
  field_simp at hl
  nlinarith only [hl]

end

end SpectralGapDiscovery
