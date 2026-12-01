"""Certified open-box gaps of the one-species PVBS Hamiltonian.

NumPy constructs a positive test vector. Python integers certify the
componentwise spectral enclosure for the two-particle matrix. The manuscript
derives the reduction from the full spin space to the first two sectors.
"""

from fractions import Fraction
from itertools import combinations
from math import ceil, floor

import numpy as np


def square_pairs(ell):
    return box_pairs(ell, 2)


def box_pairs(ell, dimension):
    side = ell + 1
    site_count = side**dimension
    neighbors = [[] for _ in range(site_count)]
    outgoing = [0] * site_count
    incoming = [0] * site_count
    strides = [side**axis for axis in range(dimension)]
    for site in range(site_count):
        for stride in strides:
            if (site // stride) % side == ell:
                continue
            other = site + stride
            outgoing[site] += 1
            incoming[other] += 1
            neighbors[site].append(other)
            neighbors[other].append(site)

    pairs = list(combinations(range(site_count), 2))
    index = {pair: row for row, pair in enumerate(pairs)}
    rows = []
    diagonal_counts = []
    for i, j in pairs:
        row = [index[tuple(sorted((k, j)))] for k in neighbors[i] if k != j]
        row += [index[tuple(sorted((i, k)))] for k in neighbors[j] if k != i]
        rows.append(row)
        diagonal_counts.append((outgoing[i]+outgoing[j], incoming[i]+incoming[j]))
    return rows, diagonal_counts


def first_sector_above(ell, hop, bound):
    """Sylvester criterion for the row Gram matrix of the path differences."""
    previous, current = 1, 1-bound
    for _ in range(1, ell):
        assert current > 0
        previous, current = current, (1-bound)*current - hop**2*previous
    assert current > 0


def certify_square_gap(ell, coupling, graph):
    return certify_box_gap(ell, coupling, graph, 2)


def certify_box_gap(ell, coupling, graph, dimension, *, witness_bits=52):
    p, q = coupling.as_integer_ratio()
    denom = p*p + q*q
    rows, counts = graph
    diag = [out*p*p + inc*q*q for out, inc in counts]
    hop = Fraction(p*q, denom)
    # A zero sentinel represents missing neighbors at boundaries or collisions.
    m = len(rows)
    shift = 2*dimension
    adjacency = np.array([row + [m]*(4*dimension-len(row)) for row in rows]).T.copy()
    shifted_diag = shift - np.asarray(diag, dtype=float)/denom
    v = np.ones(m + 1)
    v[-1] = 0
    for _ in range(60):
        for _ in range(100):
            w = shifted_diag*v[:-1] + float(hop)*v[adjacency].sum(axis=0)
            v[:-1] = w/w.max()
        ratios = shift - shifted_diag - float(hop)*v[adjacency].sum(axis=0)/v[:-1]
        if np.ptp(ratios) < 1e-9:
            break

    # Preserve relative accuracy even at the smallest component near a corner.
    witness = [round(float(x)*2**witness_bits) for x in v[:-1]]
    assert min(witness) > 0
    products = [a*witness[i] - p*q*sum(witness[j] for j in row)
                for i, (a, row) in enumerate(zip(diag, rows))]
    ratios = [Fraction(h, denom*x) for h, x in zip(products, witness)]
    lo, hi = min(ratios), max(ratios)
    assert lo > 0 and hi-lo < Fraction(1, 10**8)
    # Outward rounding keeps the CSV independently usable.
    scale = 10**8
    upper = ceil(hi*scale)
    first_sector_above(ell, hop, Fraction(upper, scale))
    return floor(lo*scale), upper
