import SpectralGapDiscovery
import Lean.Util.CollectAxioms

open Lean Elab Command

#print axioms SpectralGapDiscovery.discrete_sobolev_variance
#print axioms SpectralGapDiscovery.discrete_sobolev_variance_sharp
#print axioms SpectralGapDiscovery.product_threshold_lower_bound
#print axioms SpectralGapDiscovery.product_threshold_liminf_fixed_dimension
#print axioms SpectralGapDiscovery.no_dimension_independent_product_bound
#print axioms SpectralGapDiscovery.helmholtz_prefactor_uniform
#print axioms SpectralGapDiscovery.helmholtz_product_bounds
#print axioms SpectralGapDiscovery.helmholtz_continuum_limits
#print axioms SpectralGapDiscovery.helmholtz_prefactor_iterated_limit
#print axioms SpectralGapDiscovery.admissible_product_high_dimension_limit
#print axioms SpectralGapDiscovery.admissible_product_high_dimension_liminf
#print axioms SpectralGapDiscovery.admissible_threshold_lt_lemm_xiang
#print axioms SpectralGapDiscovery.SpinProjectors.weighted_knabe
#print axioms SpectralGapDiscovery.complex_helmholtz_spectral_gap

/- Inspect project modules by origin, including private and generated declarations. -/
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless `SpectralGapDiscovery |>.isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    declarations := declarations + 1
    if info.isTheorem then theorems := theorems + 1
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} depends on unexpected axiom {ax}"
  unless theorems > 0 do throwError "No project theorems inspected"
  logInfo m!"Checked {declarations} declarations, including {theorems} theorems."
