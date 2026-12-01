#!/bin/sh
# Run LeanChecker.replayFromImports (exported as replayFromImports) in a
# separate process for each module, including the top-level composition.
set -eu
cd "$(dirname "$0")"
for module in SpectralGapDiscovery.Autocorrelation \
              SpectralGapDiscovery.SobolevVariance \
              SpectralGapDiscovery.HelmholtzWeights \
              SpectralGapDiscovery.ContinuumAsymptotics \
              SpectralGapDiscovery.WeightedKnabe \
              SpectralGapDiscovery
do
  printf 'import LeanChecker\n#eval replayFromImports `%s\n' "$module" | lake env lean --stdin
  printf 'Kernel replay passed: %s\n' "$module"
done
