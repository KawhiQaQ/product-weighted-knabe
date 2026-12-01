"""Certify the square-lattice map and the cubic-box point in Fig. 6."""

import csv
from fractions import Fraction
from math import ceil, floor
from pathlib import Path

if __package__:
    from .plot_knabe import box_helmholtz_threshold, coefficients, lx_interpolated_weights, square_thresholds
    from .pvbs import box_pairs, certify_box_gap, certify_square_gap, square_pairs
else:
    from plot_knabe import box_helmholtz_threshold, coefficients, lx_interpolated_weights, square_thresholds
    from pvbs import box_pairs, certify_box_gap, certify_square_gap, square_pairs


def classify(gap_lo, gap_hi, helm, parabola):
    h_lo, h_hi, _ = helm
    p_lo, p_hi, _ = parabola
    assert h_hi < p_lo
    if gap_lo > p_hi:
        return "both"
    if gap_lo > h_hi and gap_hi <= p_lo:
        return "helm"
    if gap_hi <= h_lo:
        return "neither"
    raise ValueError("A threshold overlaps the spectral enclosure")


def fixed_point(n, digits):
    scale = 10**digits
    return f"{n // scale}.{n % scale:0{digits}d}"


def write_map():
    records = []
    for ell in range(7, 14):
        graph = square_pairs(ell)
        helm, parabola = square_thresholds(ell)
        for j in range(27):
            coupling = Fraction(134+j, 200)
            lo, hi = certify_square_gap(ell, coupling, graph)
            state = classify(Fraction(lo, 10**8), Fraction(hi, 10**8), helm, parabola)
            records.append([ell, fixed_point((134+j)*5, 3),
                            fixed_point(lo, 8), fixed_point(hi, 8),
                            fixed_point(floor(helm[0]*10**12), 12),
                            fixed_point(ceil(helm[1]*10**12), 12),
                            fixed_point(floor(parabola[0]*10**12), 12),
                            fixed_point(ceil(parabola[1]*10**12), 12), state])

    dest = Path(__file__).with_name("pvbs_map.csv")
    with dest.open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["ell", "lambda", "gap_lower", "gap_upper", "helm_lower", "helm_upper",
                         "parabolic_lower", "parabolic_upper", "state"])
        writer.writerows(records)


def cubic_lx_minimum():
    """Minimize over the site interpolation on [0,1] at fixed bond weights."""
    def trial(x):
        return coefficients(3, *lx_interpolated_weights(6, x))

    def second_constraint(x):
        return 225*x**2 + 350*x - 63

    # Clearing the common factors leaves polynomials of degree at most four.
    # Five rational samples suffice to verify the identities.
    k4_at_zero = trial(Fraction(0))[4]
    for k in range(5):
        x = Fraction(k, 4)
        k0, k1, k2, k3, k4 = trial(x)
        _, d = lx_interpolated_weights(6, x)
        qd = sum(v*v for v in d)
        assert k3-k1 == -784*qd*(101*x*x + 54*x - 27)
        assert k3-k2 == -112*qd*second_constraint(x)
        assert k4 == k4_at_zero*((x+3)/3)**4
        u, v, w = 1-x, 29*x+35, 7*x*x+18*x+39
        assert (k0+k3-2*k1)/k4 == 9*u*v*w/(896*(x+3)**4)
        derivative = -v*w + 29*u*w + u*v*(14*x+18)
        assert (x+3)*derivative-4*u*v*w == -16*(117*x**3 + 193*x*x + 447*x + 267)

    # Both constraint polynomials increase on [0,1]. The second root binds.
    left, right = Fraction("0.16293379948"), Fraction("0.16293379950")
    assert 101*right**2 + 54*right - 27 < 0
    assert second_constraint(left) < 0 < second_constraint(right)
    def threshold(x):
        k0, k1, _, k3, k4 = trial(x)
        return (k0+k3-2*k1)/k4

    return threshold(right), threshold(left)


def write_cube():
    ell = 6
    graph = box_pairs(ell, 3)
    assert len(graph[0]) == 58653
    lo, hi = certify_box_gap(ell, Fraction(57, 100), graph, 3, witness_bits=80)
    gap = Fraction(lo, 10**8), Fraction(hi, 10**8)
    helm_lo, helm_hi, prefactor_lo = box_helmholtz_threshold(3, ell)
    lx_lo, lx_hi = cubic_lx_minimum()
    assert Fraction("0.13743112") <= gap[0] <= gap[1] <= Fraction("0.13743113")
    assert helm_hi < Fraction("0.136081212") < gap[0]
    assert gap[1] < Fraction("0.1405636489") < lx_lo <= lx_hi < Fraction("0.1405636491")
    assert prefactor_lo > Fraction("0.97327")
    assert prefactor_lo*(gap[0]-helm_hi) > Fraction("0.001313")

    dest = Path(__file__).with_name("pvbs_cube.csv")
    with dest.open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["quantity", "lower", "upper"])
        for name, lower, upper in (("helm", helm_lo, helm_hi), ("gap", *gap),
                                   ("lx", lx_lo, lx_hi)):
            writer.writerow([name, fixed_point(floor(lower*10**12), 12),
                             fixed_point(ceil(upper*10**12), 12)])


if __name__ == "__main__":
    write_map()
    write_cube()
