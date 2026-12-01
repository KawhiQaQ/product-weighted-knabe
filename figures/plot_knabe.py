"""Generate the five manuscript figures with Python 3, Matplotlib and NumPy.

The dimension comparison uses the fixed-D lower bound, the K=D+5 upper bound, and continuumPhi
from ContinuumAsymptotics.lean. Its trial parameters are 1.606 (D=2), 2.32
(D=3), and (D+2)/2 otherwise. The shaded interval encloses both the liminf
and the limsup of the optimized threshold divided by D after the box limit.

The finite-box comparison uses K0,...,K4 from SobolevVariance.lean. The parabolas use
Eq. (3.15) of Lemm & Xiang, arXiv:2112.07756. The Helmholtz weights use
r = ell/(ell+2a) and the smaller positive root of the two constraints.
Each finite-box weight comparison is computed at 80 decimal digits.
The construction diagram uses the same finite weights and constraint roots.
The PVBS application uses rational bounds on both thresholds and the spectrum.
At ell = 10 it also checks the minimum over the Lemm-Xiang site interpolation.
"""

import csv
from decimal import Decimal, getcontext
from fractions import Fraction
from math import isqrt
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patheffects import withStroke
from matplotlib.ticker import FixedLocator, NullLocator, ScalarFormatter
import numpy as np

if __package__:
    from .pvbs import certify_square_gap, square_pairs
else:
    from pvbs import certify_square_gap, square_pairs


FIGURES = Path(__file__).resolve().parent
PDF_DIR = FIGURES.parent / "output" / "pdf"
LENGTHS = [10, 12, 16, 24, 32, 48, 64, 96, 128]
SMALL_D_PARAMS = {2: Decimal("1.606"), 3: Decimal("2.32")}
getcontext().prec = 80

TEAL, RUST, BLUE, INK = "#006D73", "#A84D23", "#455C8B", "#22292C"
NEW_STYLE = dict(color=TEAL, marker="o", markersize=3.3, linewidth=1.65)
OLD_STYLE = dict(color=RUST, marker="s", markersize=3.6, markerfacecolor="white",
                 markeredgewidth=0.9, linewidth=1.25, linestyle=(0, (4, 2)))
plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 8.5, "mathtext.fontset": "dejavusans",
    "axes.labelsize": 9, "axes.labelcolor": INK, "text.color": INK,
    "axes.spines.top": False, "axes.spines.right": False,
    "axes.edgecolor": "#758083", "axes.linewidth": 0.65,
    "xtick.color": INK, "ytick.color": INK, "xtick.labelsize": 8, "ytick.labelsize": 8,
    "xtick.major.width": 0.6, "ytick.major.width": 0.6, "axes.axisbelow": True,
    "legend.fontsize": 7.4, "legend.frameon": False, "pdf.fonttype": 42,
})


def profile_bound(dim, a):
    tanh = np.tanh(a)
    sech_sq = 1 / np.cosh(a)**2
    mean = 1 - tanh / a
    square_mean = 1 - 1.5 * tanh / a + sech_sq / 2
    energy = 2 * a * tanh - 2 * a**2 * sech_sq
    return energy / (2 * square_mean) * (square_mean / mean**2)**dim


def grid(ax):
    ax.grid(axis="y", color="#DAE0E0", linewidth=0.55)
    ax.tick_params(direction="out", length=3, pad=3)


def log_ticks(ax, ticks):
    ax.set_xscale("log", base=2)
    ax.xaxis.set_major_locator(FixedLocator(ticks))
    ax.xaxis.set_major_formatter(ScalarFormatter())
    ax.xaxis.set_minor_locator(NullLocator())


def save(fig, name):
    PDF_DIR.mkdir(parents=True, exist_ok=True)
    fig.savefig(PDF_DIR / (name + ".pdf"), facecolor="white")
    fig.savefig(FIGURES / (name + ".png"), dpi=300, facecolor="white")
    plt.close(fig)


def dimension_figure():
    fig, (low, high) = plt.subplots(1, 2, figsize=(7.08, 3.02))
    fig.subplots_adjust(left=.086, right=.981, bottom=.172, top=.86, wspace=.355)
    for ax in (low, high):
        grid(ax)
    low.set_title("(a)  Fixed-dimension comparison", loc="left", fontsize=9.4, pad=10)
    dims = np.arange(2, 13)
    params = [float(SMALL_D_PARAMS[d]) if d in SMALL_D_PARAMS else (d + 2) / 2 for d in dims]
    trial = np.array([profile_bound(d, a) for d, a in zip(dims, params)])
    baseline = 5 * (6 / 5)**dims
    assert np.all(trial < baseline)
    assert 7.12130 < trial[0] < 7.12132 and 8.29272 < trial[1] < 8.29274
    low.plot(dims, baseline, label="Lemm–Xiang", **OLD_STYLE)
    low.plot(dims, trial, label="Helmholtz trial", **NEW_STYLE)
    low.set(xlim=(1.75, 12.3), ylim=(0, 48), xticks=[2, 4, 6, 8, 10, 12],
            yticks=[0, 10, 20, 30, 40], xlabel=r"Dimension $D$",
            ylabel=r"Large-box coefficient of $\ell^{-2}$")
    low.legend(loc="upper left", borderaxespad=.5)

    high.set_title("(b)  The high-dimensional limit", loc="left", fontsize=9.4, pad=10)
    dims = np.arange(8, 513)
    lower = np.exp((dims + 1) * np.log1p(1 / dims)) / 2
    upper = (np.e / 2) * (dims + 5)**3 / (dims * (dims + 3)**2)
    limit = np.e / 2
    assert np.all((limit < lower) & (lower < upper))
    high.fill_between(dims, lower, upper, color="#DFEFED", linewidth=0)
    high.plot(dims, upper, color=TEAL, linewidth=1.7, label=r"Explicit upper bound $U_D/D$")
    high.plot(dims, lower, color=BLUE, linewidth=1.4, linestyle="-.",
              label=r"Universal lower bound $L_D/D$")
    high.axhline(limit, color=INK, linewidth=1.0, linestyle=(0, (2, 2)))
    log_ticks(high, [8, 32, 128, 512])
    high.set(xlim=(7.8, 540), ylim=(1.25, 3.22),
             xlabel=r"Dimension $D$ (log scale)", ylabel=r"Large-box coefficient / $D$")
    high.set_yticks([limit, 2, 2.5, 3], [r"$e/2$", "2", "2.5", "3"])
    high.legend(loc="upper right", borderaxespad=.35, handlelength=2.4,
                frameon=True, facecolor="white", edgecolor="none", framealpha=1)
    save(fig, "fig1_dimension_bounds")


def dot(xs, ys):
    return sum(x * y for x, y in zip(xs, ys))


def adjacent(xs):
    return dot(xs, xs[1:])


def lx_weights(n, sqrt_two=None):
    if sqrt_two is None:
        sqrt_two = Decimal(2).sqrt()
    return lx_interpolated_weights(n, 2 * (sqrt_two - 1) / n)


def lx_interpolated_weights(n, eta):
    c = [n + (n - 1) * j - j**2 for j in range(n)]
    d = [(1 - eta) * (n + 1 + n*i - i**2) + eta * (n + 2)**2 / 4 for i in range(n + 1)]
    return c, d


def positive_root(a, b, c):
    assert a > 0 and c < 0
    return (-b + (b*b - 4*a*c).sqrt()) / (2*a)


def helmholtz_construction(n, a):
    r = n / (n + 2*a)
    c = [1 - (r**(j + 1) + r**(n - j)) / (1 + r**(n + 1)) for j in range(n)]
    midpoint = [(x + y) / 2 for x, y in zip([0] + c, c + [0])]
    q, ac, s, p = dot(c, c), adjacent(c), sum(c), dot(c, midpoint)
    polys = [((n+1)*ac - s*s, 2*(ac-p)*s, ac*dot(midpoint, midpoint) - p*p),
             (n*q - s*s, q*(2*s-c[0]) - 2*p*s, q*adjacent(midpoint) - p*p)]
    return c, midpoint, polys


def helmholtz_weights(n, a):
    c, midpoint, polys = helmholtz_construction(n, a)
    shift = min(positive_root(*coeffs) for coeffs in polys)
    return c, [x + shift for x in midpoint]


def coefficients(dim, c, d):
    n = len(c)
    qc, qd = dot(c, c), dot(d, d)
    k0 = qc * qd**(dim - 1)
    k1 = adjacent(c) * qd**(dim - 1)
    k2 = qc * adjacent(d) * qd**(dim - 2)
    k3 = dot(c, d)**2 * qd**(dim - 2)
    k4 = sum(c)**2 * sum(d)**(2 * (dim - 1)) / (n * (n + 1)**(dim - 1))
    return k0, k1, k2, k3, k4


def knabe(dim, c, d, *, saturated):
    n = len(c)
    k0, k1, k2, k3, k4 = coefficients(dim, c, d)
    for xs in (c, d):
        assert min(xs) > 0 and xs == xs[::-1]
        assert all(xs[i] <= xs[i+1] for i in range((len(xs)-1)//2))
    slack = (k3 - max(k1, k2)) / k3
    tolerance = Decimal("1e-70")
    assert slack >= -tolerance and (not saturated or abs(slack) <= tolerance)
    return n**2 * (k0 + k3 - 2*k1) / k4, k4 / k3


def enclose_helmholtz(dim, n, a, lo, hi):
    c, midpoint, polys = helmholtz_construction(n, a)
    for i, (a, b, k) in enumerate(polys):
        assert a > 0 and k < 0 and (a*lo + b)*lo + k < 0
        at_hi = (a*hi + b)*hi + k
        assert at_hi < 0 if i == 0 else at_hi > 0
    # Each K is a sum of products of positive, increasing site weights.
    return bound_coefficients(coefficients(dim, c, [m+lo for m in midpoint]),
                              coefficients(dim, c, [m+hi for m in midpoint]))


def bound_coefficients(lower, upper):
    num_lo = lower[0] + lower[3] - 2*upper[1]
    num_hi = upper[0] + upper[3] - 2*lower[1]
    assert num_lo > 0
    return num_lo / upper[4], num_hi / lower[4], lower[4] / upper[3]


def check_gap_example():
    n = 32
    _, threshold_hi, prefactor_lo = enclose_helmholtz(
        3, n, Fraction("2.32"), Fraction("0.089596420428"), Fraction("0.089596420429"))
    assert n**2 * threshold_hi < Fraction("7.27405") and prefactor_lo > Fraction("0.71597")
    assert prefactor_lo * (Fraction("0.0073") - threshold_hi) > Fraction("0.00014")


def box_helmholtz_threshold(dim, ell):
    # Locate the candidate root in decimals, then prove the bracket in rationals.
    a = SMALL_D_PARAMS[dim]
    _, _, polys = helmholtz_construction(ell, a)
    root_index = int(min(positive_root(*poly) for poly in polys) * 10**14)
    return enclose_helmholtz(dim, ell, Fraction(a),
                            Fraction(root_index, 10**14), Fraction(root_index+1, 10**14))


def square_thresholds(ell):
    helm = box_helmholtz_threshold(2, ell)
    scale = 10**18
    root = isqrt(2*scale**2)
    lx_lo = coefficients(2, *lx_weights(ell, Fraction(root, scale)))
    lx_hi = coefficients(2, *lx_weights(ell, Fraction(root+1, scale)))
    assert lx_lo[3] >= max(lx_hi[1], lx_hi[2])
    return helm, bound_coefficients(lx_lo, lx_hi)


def check_lx_site_minimum(fixed_lower, gap_upper):
    """Check the minimum for fixed Lemm-Xiang bond weights in Appendix F."""
    def threshold(x):
        k0, k1, _, k3, k4 = coefficients(2, *lx_interpolated_weights(10, x))
        return (k0 + k3 - 2*k1) / k4

    def site_slack(x):
        return 143 - 1342*x - 2257*x*x

    # Each side is at most quadratic, so three exact evaluations certify each identity.
    for x in (Fraction(0), Fraction(1, 2), Fraction(1)):
        k0, k1, k2, k3, k4 = coefficients(2, *lx_interpolated_weights(10, x))
        assert k3 - k1 == 484*(1183 - 6110*x - 17105*x*x)
        assert k3 - k2 == 1980*site_slack(x)
        assert k4 == 212960*(13 + 5*x)**2
        numerator = 1651 - 1430*x - 5405*x*x
        assert k0 + k3 - 2*k1 == 1452*numerator
        # Clearing the positive denominator in the derivative leaves this factor.
        assert (-1430 - 10810*x)*(13 + 5*x) - 10*numerator == -7020*(5 + 19*x)

    # Both slacks decrease for x >= 0. The first stays positive past the second's root.
    x_lo, x_hi = Fraction("0.09224618"), Fraction("0.09224619")
    _, k1, _, k3, _ = coefficients(2, *lx_interpolated_weights(10, Fraction(1, 10)))
    assert 0 < x_lo < x_hi < Fraction(1, 10) and k3 > k1
    assert site_slack(x_lo) > 0 > site_slack(x_hi)
    # The threshold is decreasing on the bracket (see the derivative in Appendix F).
    assert gap_upper < Fraction("0.055428068") < threshold(x_hi)
    assert threshold(x_hi) < threshold(x_lo) < Fraction("0.055428070") < fixed_lower


def pvbs_figure():
    ell = 10
    (h_lo, h_hi, p_lo), (t_lo, t_hi, _) = square_thresholds(ell)
    assert Fraction("0.05456210") < h_lo <= h_hi < Fraction("0.05456211")
    assert Fraction("0.05666402") < t_lo <= t_hi < Fraction("0.05666403")
    assert p_lo > Fraction("0.88735")

    graph = square_pairs(ell)
    records = []
    for i in range(296, 303):
        coupling = Fraction(i, 400)
        lo, hi = certify_square_gap(ell, coupling, graph)
        if coupling == Fraction(3, 4):
            assert 5473796 <= lo <= hi <= 5473798
            assert p_lo*(Fraction(lo,10**8)-h_hi) > Fraction("0.000155")
            assert Fraction(hi,10**8) < t_lo
            check_lx_site_minimum(t_lo, Fraction(hi, 10**8))
        records.append((coupling, lo, hi))
    with (FIGURES / "pvbs_gaps.csv").open("w", newline="") as dest:
        writer = csv.writer(dest)
        writer.writerow(["lambda", "gap_lower", "gap_upper"])
        for coupling, lo, hi in records:
            writer.writerow([f"{float(coupling):.4f}", f"{lo/10**8:.8f}", f"{hi/10**8:.8f}"])

    fig, ax = plt.subplots(figsize=(3.43, 2.10))
    fig.subplots_adjust(left=.19, right=.97, bottom=.24, top=.95)
    grid(ax)
    x = [float(r) for r, _, _ in records]
    gaps = [(lo+hi)/(2*10**8) for _, lo, hi in records]
    ax.axhspan(float(h_hi), float(t_lo), color="#DFEFED", zorder=0)
    ax.axhline(float(t_lo), color=RUST, ls="--", lw=1.2)
    ax.axhline(float(h_hi), color=TEAL, lw=1.3)
    ax.plot(x, gaps, marker="o", markersize=3.8, color=INK, linewidth=.8)
    ax.text(.7407, gaps[0]+.00008, r"Box gap $\gamma_{10}$", va="center", fontsize=7.5)
    ax.text(.7552, float(t_lo)+.0002, "Parabolic", ha="right", va="bottom", color=RUST, fontsize=7.5)
    ax.text(.740, float(h_hi)-.00018, "Helmholtz", va="top", color=TEAL, fontsize=7.5)
    ax.set(xlim=(.7393,.7557), ylim=(.0522,.0593), xticks=[.740,.745,.750,.755],
           yticks=[.053,.055,.057,.059], xlabel=r"PVBS coupling $\lambda$",
           ylabel="Energy")
    save(fig, "fig_pvbs_certificate")


def geometry_figure():
    fig, (box, pairs) = plt.subplots(1, 2, figsize=(3.43, 1.61),
                                     gridspec_kw={"width_ratios": [1.05, 1.12]})
    fig.subplots_adjust(left=.025, right=.985, bottom=.03, top=.84, wspace=.15)
    for ax in (box, pairs):
        ax.set_aspect("equal")
        ax.set_anchor("N")
        ax.axis("off")
    box.set_title("(a)  Open box", loc="left", fontsize=8.3, pad=4)
    pairs.set_title("(b)  Bond overlaps", loc="left", fontsize=8.3, pad=4)
    lattice = dict(color="#ADB9BD", lw=.6, zorder=1)
    for i in range(5):
        box.plot([0, 4], [i, i], **lattice)
        box.plot([i, i], [0, 4], **lattice)
        box.text(i, -.19, str(i), ha="center", va="top", fontsize=6.6)
        box.text(-.17, i, str(i), ha="right", va="center", fontsize=6.6)
    x, y = np.meshgrid(range(5), range(5))
    box.scatter(x, y, s=5, color="#475B60", zorder=3)
    box.plot([1, 2], [2, 2], color=TEAL, lw=3, solid_capstyle="butt", zorder=4)
    box.annotate(r"$c_1 d_2$", xy=(1.5, 2), xytext=(2.8, 3.45), fontsize=8,
                 ha="center", bbox=dict(facecolor="white", edgecolor="none", pad=.45),
                 arrowprops=dict(arrowstyle="-", color=INK, lw=.7))
    box.set(xlim=(-.58, 4.25), ylim=(-.62, 4.28))
    def bond(x0, y0, x1, y1, color, width=2.1):
        pairs.plot([x0, x1], [y0, y1], lw=width, color=color, solid_capstyle="butt")
        pairs.scatter([x0, x1], [y0, y1], s=5, color=INK, zorder=3)
    for (x0, y0), name in zip([(0, 1.85), (2.65, 1.85), (0, 0), (2.65, 0)],
                              [r"$K_0$", r"$K_1$", r"$K_2$", r"$K_3$"]):
        bond(x0, y0, x0+.8, y0, TEAL, width=3.3 if name == r"$K_0$" else 2.1)
        if name == r"$K_0$":
            pairs.plot([x0, x0+.8], [y0, y0], color=RUST, lw=1.5,
                       ls=(0, (2.2, 1.6)), dash_capstyle="butt",
                       path_effects=[withStroke(linewidth=2, foreground="white")])
        elif name == r"$K_1$":
            bond(x0+.8, y0, x0+1.6, y0, RUST)
        elif name == r"$K_2$":
            pairs.vlines([x0, x0+.8], y0, y0+.8, **lattice)
            bond(x0, y0+.8, x0+.8, y0+.8, RUST)
        else:
            bond(x0+.8, y0, x0+.8, y0+.8, RUST)
        midpoint = x0 + (.8 if name == r"$K_1$" else .4)
        pairs.text(midpoint, y0-.32, name, ha="center", va="top", fontsize=8)
    pairs.set(xlim=(-.3, 4.55), ylim=(-.95, 2.88))
    save(fig, "fig_edge_geometry")


def construction_figure():
    n, a = 12, SMALL_D_PARAMS[3]
    c, m, polys = helmholtz_construction(n, a)
    roots = [positive_root(*p) for p in polys]
    beta = min(roots)
    c, d = helmholtz_weights(n, a)
    knabe(3, c, d, saturated=True)
    fig, (weights, constraints) = plt.subplots(1, 2, figsize=(7.08, 2.52))
    fig.subplots_adjust(left=.08, right=.987, bottom=.20, top=.85, wspace=.36)
    for ax in (weights, constraints):
        grid(ax)
    weights.set_title("(a)  From bond to site weights", loc="left", fontsize=9.4, pad=8)
    sites = np.arange(n+1)
    weights.plot(sites[:-1]+.5, c, lw=0, marker="o", ms=4.0, mfc="white", mec=INK,
                 label=r"Bond $c_j$", zorder=4)
    weights.plot(sites, m, ls="--", marker="s", ms=2.7, lw=1, color=BLUE,
                 label=r"Midpoint $m_i$")
    weights.plot(sites, d, ls="-", marker="^", ms=3.3, lw=1.4, color=TEAL,
                 label=r"Shifted $d_i$")
    weights.set(xlim=(-.3, n+.3), ylim=(0, 1.17), xticks=[0,3,6,9,12],
                xlabel="Position in lattice spacings", ylabel="Weight")
    weights.legend(loc="upper center", ncol=3, fontsize=6.8, handlelength=1.2,
                   columnspacing=.7, handletextpad=.35)
    constraints.set_title("(b)  Choosing the shift", loc="left", fontsize=9.4, pad=8)
    q = dot(c, c)
    norm = q * (q-adjacent(c))
    end = float(max(roots))*1.12
    z = np.linspace(0, end, 220)
    constraints.axvspan(0, float(beta), color="#DFEFED", lw=0, zorder=0)
    constraints.axhline(0, color=INK, lw=.8)
    for poly, root, color, ls, label, marker in zip(polys, roots, [BLUE,RUST], ["--","-"],
                                                     [r"$F_1$",r"$F_2$"], ["o","s"]):
        vals = np.polyval([float(v/norm) for v in poly], z)
        constraints.plot(z, vals, color=color, ls=ls, lw=1.6, label=label)
        constraints.plot(float(root), 0, color=color, marker=marker, ms=4, zorder=4)
    constraints.axvline(float(beta), ls=":", color=TEAL, lw=1.15)
    constraints.set(xlim=(0,end), xlabel=r"Uniform shift $z$", ylabel=r"$F_i(z)/(Q_c E)$")
    constraints.legend(loc="upper left", ncol=2, handlelength=1.7)
    save(fig, "fig_weight_construction")


def box_figure():
    fig, axes = plt.subplots(2, 2, figsize=(7.08, 4.55), sharex=True, sharey="row")
    fig.subplots_adjust(left=.102, right=.98, top=.817, bottom=.105, hspace=.32, wspace=.13)
    rows = []
    for col, (dim, a) in enumerate(SMALL_D_PARAMS.items()):
        upper, lower = axes[:, col]
        upper.set_title(rf"$D={dim},\quad a={a}$", fontsize=10, pad=6)
        for ax in (upper, lower):
            grid(ax)
            log_ticks(ax, [10, 16, 32, 64, 128])
            ax.set_xlim(9, 144)
        lower.set_xlabel(r"Box length $\ell$ (log scale)")
        old_results, new_results = [], []
        for n in LENGTHS:
            old = knabe(dim, *lx_weights(n), saturated=False)
            new = knabe(dim, *helmholtz_weights(n, a), saturated=True)
            old_results.append(old)
            new_results.append(new)
            rows.append((dim, n, a, *old, *new))
        for results, label, style in ((old_results, "Lemm–Xiang parabolic weights", OLD_STYLE),
                                      (new_results, "Shifted Helmholtz weights", NEW_STYLE)):
            threshold, prefactor = np.array(results, dtype=float).T
            upper.plot(LENGTHS, threshold, label=label, **style)
            lower.plot(LENGTHS, prefactor, **style)
    axes[0, 0].set_ylabel(r"Scaled threshold $\ell^2 t_\ell$")
    axes[1, 0].set_ylabel(r"Gap prefactor $K_4/K_3$")
    for ax, label in zip(axes[0], "ab"):
        ax.text(.035, .94, f"({label})", transform=ax.transAxes, ha="left", va="top", fontsize=8)
    for ax, label in zip(axes[1], "cd"):
        ax.text(.965, .94, f"({label})", transform=ax.transAxes, ha="right", va="top", fontsize=8)
    handles, labels = axes[0, 0].get_legend_handles_labels()
    fig.legend(handles, labels, loc="upper center", ncol=2, bbox_to_anchor=(.53, .98),
               columnspacing=2.0, handlelength=2.8, fontsize=8.5)
    save(fig, "fig2_finite_boxes")

    with (FIGURES / "finite_boxes.csv").open("w", newline="") as dest:
        writer = csv.writer(dest)
        writer.writerow(["D", "ell", "helmholtz_a", "lx_scaled_threshold", "lx_prefactor",
                         "helmholtz_scaled_threshold", "helmholtz_prefactor"])
        for dim, n, a, *values in rows:
            writer.writerow([dim, n, a, *(format(v, ".12f") for v in values)])


if __name__ == "__main__":
    check_gap_example()
    geometry_figure()
    dimension_figure()
    construction_figure()
    box_figure()
    pvbs_figure()
