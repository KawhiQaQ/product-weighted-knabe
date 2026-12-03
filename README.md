# Sharp high-dimensional threshold in the product-weighted Knabe spectral-gap criterion

[Paper and abstract](https://kawhiqaq.github.io/product-weighted-knabe/) · [Full text (PDF)](https://kawhiqaq.github.io/product-weighted-knabe/paper.pdf)

This repository contains the Lean 4 proofs and the code and data used to reproduce the figures.

For frustration-free nearest-neighbor projector Hamiltonians on a $D$-dimensional torus, the optimal large-box threshold coefficient among admissible product weights grows as $(e/2)D+o(D)$ in high dimension. The Lean development proves the matching bounds and the finite-volume operator criterion. Separate Python calculations certify the local gaps used for the square and cubic PVBS examples.

## Cite the paper

[DOI: 10.5281/zenodo.24787540](https://doi.org/10.5281/zenodo.24787540) · [Download BibTeX](docs/paper.bib)

```bibtex
@misc{tan2026knabe,
  author    = {Tan, Hao and Zhang, Qimin and Liao, Yinsheng},
  title     = {Sharp high-dimensional threshold in the product-weighted {Knabe} spectral-gap criterion},
  year      = {2026},
  month     = dec,
  publisher = {Zenodo},
  note      = {Preprint},
  doi       = {10.5281/zenodo.24787540},
  url       = {https://doi.org/10.5281/zenodo.24787540}
}
```

The MIT license covers the software in this repository.

## Verify the proofs

Install [elan](https://github.com/leanprover/elan). From the repository root, run:

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
sh replay.sh
```

The toolchain file selects Lean 4.36.0, and the Lake manifest pins mathlib. The [main module](lean/SpectralGapDiscovery.lean) assembles the complex Hilbert-space result. The [continuum estimates](lean/SpectralGapDiscovery/ContinuumAsymptotics.lean) contain the sharp high-dimensional limit. `Audit.lean` checks the project declarations against `propext`, `Classical.choice`, and `Quot.sound`. The replay script checks each project module with LeanChecker.

## Reproduce the figures and spectral enclosures

The figure scripts were tested with Python 3.13. With Python and [Tectonic](https://tectonic-typesetting.github.io/) installed, run these commands from the repository root:

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r figures/requirements.txt
cd figures
python plot_knabe.py
python certificate_map.py
tectonic pvbs_map.tex
```

The first script writes Figs. 1–5 to `output/pdf/`. The second recomputes the data for Fig. 6. Tectonic reads those tables and produces `figures/pvbs_map.pdf`. Run Python with its default assertions enabled so that the certificate checks execute.

| File | Contents |
| --- | --- |
| [finite_boxes.csv](figures/finite_boxes.csv) | Finite-box thresholds and prefactors in two and three dimensions |
| [pvbs_gaps.csv](figures/pvbs_gaps.csv) | Certified local gaps for the 11 × 11 square at seven couplings |
| [pvbs_map.csv](figures/pvbs_map.csv) | Gap and threshold intervals for the 189 square-lattice points in Fig. 6(a) |
| [pvbs_cube.csv](figures/pvbs_cube.csv) | The two thresholds and the local gap for the 7 × 7 × 7 cube at λ = 0.57 |

On the cube the local gap lies in [0.13743112, 0.13743113]. The Helmholtz threshold is below 0.136081212. With the Lemm–Xiang bond weights fixed, the minimum over the admissible site interpolation exceeds 0.1405636489.
