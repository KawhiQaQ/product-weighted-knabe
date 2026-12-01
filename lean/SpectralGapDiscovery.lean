import SpectralGapDiscovery.ContinuumAsymptotics
import SpectralGapDiscovery.WeightedKnabe

/-!
# The Helmholtz finite-size spectral-gap criterion

The entry points below compose the operator comparison with the explicit
admissible weights. The input gap can be checked on positive eigenvalues of
the unweighted open boxes. The conclusion is uniform in the torus side length.
-/

namespace SpectralGapDiscovery

open Finset BigOperators

/-- Explicit sufficient local gap at box side ℓ and dimension D. -/
noncomputable def helmholtzBoxThreshold (D ℓ : ℕ) : ℝ :=
  productDimensionUpperCoeff D / (ℓ : ℝ)^2 * (1+18*((D : ℝ)+5)/ℓ) *
    Real.exp (((D-1 : ℕ) : ℝ)/ℓ)

/-- Every positive eigenvalue of the torus Hamiltonian has the stated lower
bound as soon as every open box clears the explicit Helmholtz threshold. -/
theorem helmholtz_spectral_gap {D L ℓ : ℕ} [NeZero L] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (P : SpinProjectors D L E)
    (hD : 2 ≤ D) (hℓ : 4*(D+5) ≤ ℓ) (hL : 2*ℓ < L) {γ : ℝ}
    (hγ : helmholtzBoxThreshold D ℓ < γ)
    (hbox : ∀ t : Torus D L, ∀ μ : ℝ, 0 < μ → ∀ y : E, y ≠ 0 →
      P.boxHamiltonian ℓ t y=μ • y → γ ≤ μ)
    {μ : ℝ} (hμ : 0 < μ) {x : E} (hx : x ≠ 0) (he : P.hamiltonian x=μ • x) :
    Real.exp (-1) * Real.exp (-((D-1 : ℕ) : ℝ)/ℓ) * (γ-helmholtzBoxThreshold D ℓ) ≤ μ := by
  let c := helmholtzWeight ℓ (helmholtzRatio ℓ ((D : ℝ)+5))
  let d := transverseWeight c (knabeShift c)
  obtain ⟨hc,hd,hK,ht,hp⟩ := helmholtz_product_bounds hD hℓ
  have hsub : (D : ℝ)+5-2=D+3 := by ring
  have hT : gapThreshold D c d ≤ helmholtzBoxThreshold D ℓ := by
    simpa only [helmholtzBoxThreshold,productDimensionUpperCoeff,hsub,c,d] using ht
  have h0 : 0 ≤ helmholtzBoxThreshold D ℓ := by
    unfold helmholtzBoxThreshold productDimensionUpperCoeff; positivity
  have hg := P.weighted_knabe (by omega) hL (by omega) hc hd hK.le (h0.trans_lt hγ)
    (P.localGap_of_box_eigenvalues hbox) hμ hx he
  apply le_trans _ hg
  exact mul_le_mul hp (sub_le_sub_left hT γ) (sub_nonneg.mpr hγ.le)
    (le_trans (by positivity) hp)

/-- Complex spin Hamiltonian version. Disjoint edge terms commute, each edge
term is a Hermitian projection, and the ground state lies in their joint kernel. -/
theorem complex_helmholtz_spectral_gap {D L ℓ : ℕ} [NeZero L] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (T : TorusEdge D L → V →ₗ[ℂ] V)
    (hself : ∀ e, (T e).IsSymmetric) (hid : ∀ e x, T e (T e x)=T e x)
    (hcomm : ∀ e f, EdgesDisjoint e f → ∀ x, T e (T f x)=T f (T e x))
    (hff : ∃ x : V, x ≠ 0 ∧ ∀ e, T e x=0)
    (hD : 2 ≤ D) (hℓ : 4*(D+5) ≤ ℓ) (hL : 2*ℓ < L) {γ : ℝ}
    (hγ : helmholtzBoxThreshold D ℓ < γ)
    (hbox : ∀ t : Torus D L, ∀ μ : ℝ, 0 < μ → ∀ y : V, y ≠ 0 →
      (∑ e, if SpinProjectors.InBox ℓ t e then T e y else 0)=(μ : ℂ) • y → γ ≤ μ) :
    (∃ x : V, x ≠ 0 ∧ ∑ e, T e x=0) ∧
      ∀ μ : ℝ, 0 < μ → ∀ x : V, x ≠ 0 → (∑ e,T e x)=(μ : ℂ) • x →
        Real.exp (-1)*Real.exp (-((D-1 : ℕ) : ℝ)/ℓ)*(γ-helmholtzBoxThreshold D ℓ) ≤ μ := by
  let := InnerProductSpace.rclikeToReal ℂ V
  let := IsScalarTower.restrictScalars ℝ ℂ V
  let : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  let P := SpinProjectors.ofComplex T hself hid hcomm
  obtain ⟨z,hz,hground⟩ := hff
  refine ⟨⟨z,hz,by simp [hground]⟩,?_⟩
  intro μ hμ x hx he
  apply helmholtz_spectral_gap P hD hℓ hL hγ _ hμ hx
  · rw [P.hamiltonian_apply,RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact he
  · intro t ν hν y hy h
    apply hbox t ν hν y hy
    rw [P.boxHamiltonian_apply,RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
    exact h

end SpectralGapDiscovery
