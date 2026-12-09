"""Figures for the lattice gauge theory experiments.

Author: Mutungisa Edgar, Kabale University

Reads results/results_2d.json and results/results_4d.json (every plotted number comes from them)
and writes figures/fig1_2d_lattice.{png,tif,pdf} and figures/fig2_4d_plaquette.{png,tif,pdf}.
Style: 190 mm double-column width, Liberation Sans 7 pt, navy and blue palette, 600 dpi.
"""
import json
from pathlib import Path

import matplotlib as mpl
import matplotlib.pyplot as plt
import numpy as np
from scipy.special import iv

HERE = Path(__file__).parent
RES, FIG = HERE / "results", HERE / "figures"
FIG.mkdir(exist_ok=True)

NAVY, BLUE, LIGHT, GREY, DARK = "#14325C", "#3A8DDE", "#A9C8EC", "#8C8C8C", "#2B2B2B"
STYLE = {"U1": dict(color=NAVY, marker="o", label="U(1)"),
         "SU2": dict(color=BLUE, marker="s", label="SU(2)")}
MM = 1 / 25.4

mpl.rcParams.update({
    "font.family": "Liberation Sans", "font.size": 7, "axes.titlesize": 7, "axes.labelsize": 7,
    "xtick.labelsize": 6.5, "ytick.labelsize": 6.5, "legend.fontsize": 6.5,
    "axes.spines.top": False, "axes.spines.right": False, "axes.linewidth": 0.6,
    "xtick.major.width": 0.6, "ytick.major.width": 0.6, "lines.linewidth": 1.0,
    "axes.unicode_minus": True, "legend.frameon": False, "savefig.dpi": 600,
})


def letter(ax, s):
    ax.text(-0.18, 1.06, s, transform=ax.transAxes, fontweight="bold", fontsize=8, va="bottom")


def save(fig, stem):
    for ext in ("png", "pdf"):
        fig.savefig(FIG / f"{stem}.{ext}", bbox_inches="tight")
    fig.savefig(FIG / f"{stem}.tif", bbox_inches="tight", pil_kwargs={"compression": "tiff_lzw"})
    plt.close(fig)


def fig1():
    r = json.loads((RES / "results_2d.json").read_text())
    fig, axes = plt.subplots(2, 3, figsize=(190 * MM, 118 * MM))
    fig.subplots_adjust(wspace=0.42, hspace=0.55)

    # a: average plaquette against beta
    ax = axes[0, 0]
    bb = np.linspace(0.01, 12.5, 300)
    for g, exact in [("U1", iv(1, bb) / iv(0, bb)), ("SU2", iv(2, bb) / iv(1, bb))]:
        ax.plot(bb, exact, color=STYLE[g]["color"], lw=0.9, alpha=0.6)
        rows = r["scan"][g]
        ax.errorbar([x["beta"] for x in rows], [x["mc"] for x in rows], [1.96 * x["err"] for x in rows],
                    ls="none", ms=3.2, mfc="white", mew=0.8, **STYLE[g])
    ax.set_xlabel(r"inverse coupling $\beta$")
    ax.set_ylabel(r"average plaquette $\langle P\rangle$")
    ax.set_title("Plaquette: simulation against exact", loc="left")
    ax.legend(loc="lower right", title="points: simulation\nlines: exact", title_fontsize=6)
    letter(ax, "a")

    # b: Wilson loops against area (log scale)
    ax = axes[0, 1]
    for g in ("U1", "SU2"):
        d = r["loops"][g]
        W, E = np.array(d["W"]), np.array(d["W_err"])
        R = np.arange(1, d["rmax"] + 1)
        A = np.outer(R, R).ravel()
        Wf, Ef = W.ravel(), E.ravel()
        good = Wf > 3 * Ef
        ax.errorbar(A[good], Wf[good], 1.96 * Ef[good], ls="none", ms=3.0, mfc="white", mew=0.8,
                    **{**STYLE[g], "label": f"{STYLE[g]['label']}, $\\beta$ = {d['beta']:g}"})
        aa = np.linspace(1, A.max(), 50)
        ax.plot(aa, d["w_exact"] ** aa, color=STYLE[g]["color"], lw=0.9, alpha=0.6)
    ax.set_yscale("log")
    ax.set_xlabel("loop area $A = R\\,T$ (lattice units)")
    ax.set_ylabel(r"Wilson loop $\langle W\rangle$")
    ax.set_title("Exact area law in two dimensions", loc="left")
    ax.legend(loc="lower left")
    letter(ax, "b")

    # c: string tension from Creutz ratios
    ax = axes[0, 2]
    for k, g in enumerate(("U1", "SU2")):
        d = r["loops"][g]
        W, E = np.array(d["W"]), np.array(d["W_err"])
        Rs, chi, chie = [], [], []
        for R in range(2, d["rmax"] + 1):
            i = R - 1
            w4 = [W[i, i], W[i - 1, i - 1], W[i, i - 1], W[i - 1, i]]
            e4 = [E[i, i], E[i - 1, i - 1], E[i, i - 1], E[i - 1, i]]
            if min(w / max(e, 1e-12) for w, e in zip(w4, e4)) < 5:
                continue
            Rs.append(R)
            chi.append(-np.log(w4[0] * w4[1] / (w4[2] * w4[3])))
            chie.append(np.sqrt(sum((e / w) ** 2 for w, e in zip(w4, e4))))
        ax.errorbar(np.array(Rs) + (k - 0.5) * 0.12, chi, 1.96 * np.array(chie), ls="none", ms=3.0,
                    mfc="white", mew=0.8, **STYLE[g])
        ax.axhline(d["sigma_exact"], color=STYLE[g]["color"], lw=0.9, alpha=0.6, ls="--")
    ax.set_xlabel("loop size $R$ (Creutz ratio $\\chi(R,R)$)")
    ax.set_ylabel(r"string tension $\sigma$")
    ax.set_title("String tension: estimate against exact", loc="left")
    ax.set_xticks(range(2, r["loops"]["U1"]["rmax"] + 1))
    letter(ax, "c")

    # d: Polyakov loop correlator
    ax = axes[1, 0]
    for g in ("U1", "SU2"):
        d = r["polyakov"][g]
        C, Ce, Cx = map(np.array, (d["C"], d["C_err"], d["C_exact"]))
        t = np.arange(len(C))
        good = (C > 3 * Ce) & (t <= d["T"] // 2)
        ax.errorbar(t[good], C[good], 1.96 * Ce[good], ls="none", ms=3.0, mfc="white", mew=0.8,
                    **{**STYLE[g], "label": f"{STYLE[g]['label']}, $\\beta$ = {d['beta']:g}, $L$ = {d['L']}"})
        tt = t[t <= t[good].max() + 2]
        ax.plot(tt, Cx[tt], color=STYLE[g]["color"], lw=0.9, alpha=0.6)
    ax.set_yscale("log")
    ax.set_xlabel("time separation $t$")
    ax.set_ylabel("Polyakov loop correlator $C(t)$")
    ax.set_title("Correlations decay exponentially", loc="left")
    ax.legend(loc="lower left")
    letter(ax, "d")

    # e: effective mass
    ax = axes[1, 1]
    for k, g in enumerate(("U1", "SU2")):
        d = r["polyakov"][g]
        C, Ce = np.array(d["C"]), np.array(d["C_err"])
        ts, m, me = [], [], []
        for t in range(0, d["T"] // 4):
            if C[t + 1] > 5 * Ce[t + 1] and t >= 1:
                ts.append(t)
                m.append(np.log(C[t] / C[t + 1]))
                me.append(np.sqrt((Ce[t] / C[t]) ** 2 + (Ce[t + 1] / C[t + 1]) ** 2))
        ax.errorbar(np.array(ts) + (k - 0.5) * 0.15, m, 1.96 * np.array(me), ls="none", ms=3.0,
                    mfc="white", mew=0.8, **STYLE[g])
        ax.axhline(d["mass_exact"], color=STYLE[g]["color"], lw=0.9, alpha=0.6, ls="--")
    ax.set_xlabel("time separation $t$")
    ax.set_ylabel(r"effective mass $\ln[C(t)/C(t+1)]$")
    ax.set_title("Energy gap read from the decay rate", loc="left")
    letter(ax, "e")

    # f: connected plaquette correlation (r = 0 is the variance and is reported in text)
    ax = axes[1, 2]
    var0 = []
    for k, g in enumerate(("U1", "SU2")):
        d = r["loops"][g]
        c, ce = np.array(d["plaq_corr"])[1:], np.array(d["plaq_corr_err"])[1:]
        x = np.arange(1, len(c) + 1)
        var0.append(f"{STYLE[g]['label']} {d['plaq_corr'][0]:.3f}")
        ax.errorbar(x + (k - 0.5) * 0.15, c * 1e4, 1.96 * ce * 1e4, ls="none", ms=3.0, mfc="white", mew=0.8,
                    **STYLE[g])
    ax.axhline(0, color=GREY, lw=0.6)
    ax.set_xlabel("separation $r$ between plaquettes")
    ax.set_ylabel(r"connected correlation ($\times 10^{-4}$)")
    ax.set_title("No correlation beyond one plaquette", loc="left")
    ax.set_xticks(range(1, 5))
    ax.set_ylim(-3, 3)
    ax.text(0.03, 0.04, "variance at r = 0: " + ", ".join(var0), transform=ax.transAxes, fontsize=6,
            color=DARK)
    letter(ax, "f")

    save(fig, "fig1_2d_lattice")


def fig2():
    r = json.loads((RES / "results_4d.json").read_text())
    rows = r["rows"]
    b = np.array([x["beta"] for x in rows])
    m = np.array([x["mc"] for x in rows])
    e = np.array([x["err"] for x in rows])
    fig, axes = plt.subplots(1, 2, figsize=(140 * MM, 55 * MM))
    fig.subplots_adjust(wspace=0.45)
    ax = axes[0]
    bb = np.linspace(0.01, 4.2, 200)
    ax.plot(bb, iv(2, bb) / iv(1, bb), color=GREY, lw=0.9, ls="--",
            label="single plaquette value")
    ax.errorbar(b, m, 1.96 * e, ls="none", ms=3.2, mfc="white", mew=0.8, color=BLUE, marker="s",
                label=f"SU(2), 4D, ${r['L']}^4$ (simulation)")
    ax.set_xlabel(r"inverse coupling $\beta$")
    ax.set_ylabel(r"average plaquette $\langle P\rangle$")
    ax.set_title("Four dimensions: plaquettes interact", loc="left")
    ax.legend(loc="lower right", fontsize=6, borderaxespad=0.2)
    letter(ax, "a")
    ax = axes[1]
    w = iv(2, b) / iv(1, b)
    ax.errorbar(b, m - w, 1.96 * e, ls="none", ms=3.2, mfc="white", mew=0.8, color=NAVY, marker="o")
    ax.axhline(0, color=GREY, lw=0.6)
    ax.set_xlabel(r"inverse coupling $\beta$")
    ax.set_ylabel(r"$\langle P\rangle_{4D} - I_2(\beta)/I_1(\beta)$")
    ax.set_title("Departure from the single plaquette value", loc="left")
    letter(ax, "b")
    save(fig, "fig2_4d_plaquette")


if __name__ == "__main__":
    if (RES / "results_2d.json").exists():
        fig1()
    if (RES / "results_4d.json").exists():
        fig2()
    print("figures written to", FIG)
