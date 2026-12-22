#!/usr/bin/env python3
"""
Generate publication-grade vector & PNG figures for:
  "Explicit Optimal Random-Unitary Decompositions of Symmetric Werner-Holevo
   Channels in Infinite Prime and Composite Odd Dimensions"
  BrightBurrow Labs (https://brightburrowlabs.com)
"""

from __future__ import annotations

import json
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for k in range(2, int(n ** 0.5) + 1):
        if n % k == 0:
            return False
    return True


def is_prime_power(n: int) -> bool:
    if n < 2:
        return False
    for p in range(2, int(n ** 0.5) + 2):
        if n % p == 0:
            while n % p == 0:
                n //= p
            return n == 1
    return True


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    fig_dir = root / "paper" / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)
    with open(root / "audit_results.json", "r", encoding="utf-8") as f:
        audit = json.load(f)

    # Known symmetric Hadamard orders n = 4t <= 50:
    # 4, 8, 12 (Paley2 q=5), 16, 20 (Paley2 q=9), 24 (2*12), 28 (Paley2 q=13),
    # 32, 36 (Paley2 q=17), 40 (2*20), 44 (Williamson 4*11), 48 (4*12)
    sym_had_orders = {4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48}
    # Closed-form d = 1, 5 mod 8 verified in this work:
    closed_15 = {5, 9, 13, 17, 29, 61, 109, 125, 157, 173}

    # Classify odd d in [3, 75]
    odds = list(range(3, 76, 2))
    prior_solved = set()
    new_fam1 = set()
    new_fam2 = set()
    new_closed15 = set()
    open_d = set()

    for d in odds:
        if d == 3 or (d % 8 == 7 and is_prime(d)):
            prior_solved.add(d)
        elif d % 8 == 3 and is_prime_power((d - 1) // 2) and ((d - 1) // 2) % 4 == 1:
            new_fam1.add(d)
        elif d % 8 == 7 and ((d + 1) // 2) in sym_had_orders:
            new_fam2.add(d)
        elif d in closed_15:
            new_closed15.add(d)
        else:
            open_d.add(d)

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "legend.fontsize": 8.2,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.9), gridspec_kw={"width_ratios": [1.35, 1.0]})

    # --- Panel (a): Coverage map across odd dimensions 3 <= d <= 75 by d mod 8 ---
    residues = [1, 3, 5, 7]
    y_map = {1: 3, 5: 2, 3: 1, 7: 0}
    y_labels = [r"$d \equiv 7\ (\mathrm{mod}\ 8)$", r"$d \equiv 3\ (\mathrm{mod}\ 8)$",
                r"$d \equiv 5\ (\mathrm{mod}\ 8)$", r"$d \equiv 1\ (\mathrm{mod}\ 8)$"]

    colors = {
        "prior": "#64748b",
        "fam1": "#0284c7",
        "fam2": "#059669",
        "closed15": "#d97706",
        "open": "#e2e8f0",
    }

    for d in odds:
        y = y_map[d % 8]
        is_comp = not is_prime(d)
        marker = "s" if is_comp else "o"
        ms = 8.2 if is_comp else 8.8
        if d in prior_solved:
            c, ec, lw = colors["prior"], "#334155", 1.1
        elif d in new_fam1:
            c, ec, lw = colors["fam1"], "#0c4a6e", 1.1
        elif d in new_fam2:
            c, ec, lw = colors["fam2"], "#064e3b", 1.1
        elif d in new_closed15:
            c, ec, lw = colors["closed15"], "#78350f", 1.1
        else:
            c, ec, lw = colors["open"], "#94a3b8", 0.9

        ax1.plot(d, y, marker=marker, markersize=ms, color=c, markeredgecolor=ec, markeredgewidth=lw, zorder=3)
        ax1.text(d, y + 0.25, str(d), ha="center", va="bottom", fontsize=7.0,
                 color="#0f172a" if d not in open_d else "#64748b",
                 fontweight="bold" if (d not in open_d and d not in prior_solved) else "normal")

    # Highlight ALL odd d <= 19 resolved
    ax1.axvspan(2.0, 20.0, color="#fef3c7", alpha=0.35, zorder=1)
    ax1.text(11.0, 3.62, r"All odd $d \leq 19$ resolved", ha="center", va="center",
             fontsize=8.2, fontweight="bold", color="#92400e")

    ax1.set_yticks([0, 1, 2, 3])
    ax1.set_yticklabels(y_labels)
    ax1.set_xlim(0, 78)
    ax1.set_ylim(-0.6, 3.95)
    ax1.set_xlabel(r"Odd Hilbert-space dimension $d$")
    ax1.set_title(r"(a) Exact Optimal Decompositions ($3 \leq d \leq 75$)")
    ax1.grid(axis="x", linestyle=":", alpha=0.5, zorder=0)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)

    legend_handles = [
        plt.Line2D([0], [0], marker="o", color="w", markerfacecolor=colors["prior"], markeredgecolor="#334155",
                   markersize=7, label=r"Prior (GLL+22 $d=3$; LR21 primes $7\ \mathrm{mod}\ 8$)"),
        plt.Line2D([0], [0], marker="o", color="w", markerfacecolor=colors["fam1"], markeredgecolor="#0c4a6e",
                   markersize=7, label=r"New Family I: $d=2q+1$ ($3\ \mathrm{mod}\ 8$, prime & comp.)"),
        plt.Line2D([0], [0], marker="s", color="w", markerfacecolor=colors["fam2"], markeredgecolor="#064e3b",
                   markersize=7, label=r"New Family II: $d=2n-1$ ($7\ \mathrm{mod}\ 8$, composite)"),
        plt.Line2D([0], [0], marker="o", color="w", markerfacecolor=colors["closed15"], markeredgecolor="#78350f",
                   markersize=7, label=r"New closed-form $d \equiv 1, 5\ (\mathrm{mod}\ 8)$"),
        plt.Line2D([0], [0], marker="o", color="w", markerfacecolor=colors["open"], markeredgecolor="#94a3b8",
                   markersize=7, label="Remaining open (circles: prime, squares: composite)"),
    ]
    ax1.legend(handles=legend_handles, loc="upper center", bbox_to_anchor=(0.5, -0.17),
               ncol=2, frameon=True, framealpha=0.96, edgecolor="#cbd5e1", fontsize=7.4)

    # --- Panel (b): Audit precision across verified dimensions up to d = 173 ---
    all_recs = []
    for rec in audit["family_I"]:
        all_recs.append((rec["d"], max(rec["e_uni"], rec["e_mod2"]), max(rec["w_mod"], rec["w_gram"], rec["w_sum"]), rec.get("wh_err", -1.0), "fam1"))
    for rec in audit["family_II"]:
        all_recs.append((rec["d"], max(rec["e_uni"], rec["e_mod2"]), max(rec["w_mod"], rec["w_gram"], rec["w_sum"]), rec.get("wh_err", -1.0), "fam2"))
    for rec in audit["closed_15_mod8"]:
        all_recs.append((rec["d"], max(rec["e_uni"], rec["e_mod2"]), max(rec["w_mod"], rec["w_gram"], rec["w_sum"]), rec.get("wh_err", -1.0), "closed15"))

    # Deduplicate by d keeping max
    by_d = {}
    for d, e_err, w_err, phi_err, tag in all_recs:
        by_d[d] = (e_err, w_err, phi_err, tag)

    ds_sorted = sorted(by_d.keys())
    e_errs = [max(by_d[d][0], 1e-17) for d in ds_sorted]
    w_errs = [max(by_d[d][1], 1e-17) for d in ds_sorted]
    phi_ds = [d for d in ds_sorted if by_d[d][2] > 0]
    phi_errs = [max(by_d[d][2], 1e-17) for d in phi_ds]

    ax2.semilogy(ds_sorted, e_errs, "o-", color="#0284c7", markersize=5.2, linewidth=1.2, label=r"Matrix A ($E^\dagger E - I_d$, $|E|^2 - A_d$)")
    ax2.semilogy(ds_sorted, w_errs, "s--", color="#059669", markersize=4.8, linewidth=1.2, label=r"Matrix B ($W W^\dagger - G_m$, $W \mathbf{1}$)")
    ax2.semilogy(phi_ds, phi_errs, "D", color="#d97706", markersize=6.0, zorder=5, label=r"Full $\Phi_d(X) - \frac{1}{r}\sum U_j X U_j^\dagger$ ($d \leq 39$)")

    ax2.axhline(1e-12, color="#ef4444", linestyle=":", linewidth=1.0, alpha=0.7)
    ax2.text(170, 1.8e-12, r"$10^{-12}$ audit ceiling", ha="right", va="bottom", fontsize=7.5, color="#b91c1c")

    ax2.set_xlabel(r"Dimension $d$ (up to $d = 173$, $r = 15{,}051$ unitaries)")
    ax2.set_ylabel(r"Maximum entrywise residual ($\ell_\infty$)")
    ax2.set_title(r"(b) Machine-Precision Verification Across All Families")
    ax2.set_ylim(1e-17, 5e-11)
    ax2.set_xlim(0, 180)
    ax2.grid(True, which="both", linestyle=":", alpha=0.45)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.94, edgecolor="#cbd5e1", fontsize=7.6)

    plt.tight_layout()
    fig.savefig(fig_dir / "overview.pdf", bbox_inches="tight")
    fig.savefig(fig_dir / "overview.png", dpi=240, bbox_inches="tight")
    print(f"Saved {fig_dir / 'overview.pdf'} and overview.png")


if __name__ == "__main__":
    main()
