"""Two-dimensional U(1) and SU(2) lattice gauge theory: simulation against exact results.

Author: Mutungisa Edgar, Kabale University

Writes results/results_2d.json. Plot with plot_2d.py.

Exact 2D results used for comparison (KNOWN; infinite lattice, Wilson action; on a torus the
corrections are exponentially small in the lattice area):
  single-plaquette expectation  w = I1(beta)/I0(beta)  for U(1),  w = I2(beta)/I1(beta) for SU(2)
  Wilson loop of area A         <W> = w**A  (exact area law), so string tension sigma = -ln w
  Polyakov-loop correlator on an L x T torus:  C(t) ~ w**(L t) + w**(L (T - t)), decay rate sigma L
  plaquettes at different positions are independent, so connected correlations vanish.
References: Gattringer and Lang (2010); Migdal (1975); Driver (1989).
"""
import json
import time
from pathlib import Path

import numpy as np
from scipy.special import iv

from lattice import Lattice, U1, SU2, binned_mean

OUT = Path(__file__).parent / "results"
OUT.mkdir(exist_ok=True)
SEED = 20261209


def exact_w(group, beta):
    return float(iv(1, beta) / iv(0, beta)) if group is U1 else float(iv(2, beta) / iv(1, beta))


def plaquette_scan(group, betas, L=32, therm=100, meas=400, rng=None):
    """U(1) starts cold (all links 1): a random start can trap U(1) in a topological sector
    with winding number Q != 0, which local updates cannot leave at large beta (diagnosed in
    check_topology.py). SU(2) has no such sectors in 2D and starts hot."""
    rows = []
    for beta in betas:
        lat = Lattice(group, (L, L), beta, rng, hot=group is not U1)
        for _ in range(therm):
            lat.sweep()
        s = []
        for _ in range(meas):
            lat.sweep()
            s.append(lat.mean_plaquette())
        m, e = binned_mean(s)
        rows.append({"beta": beta, "mc": float(m), "err": float(e), "exact": exact_w(group, beta)})
        print(f"  {group.name} beta={beta:5.2f}  <P>={m:.4f}+-{e:.4f}  exact={rows[-1]['exact']:.4f}")
    return rows


def plaquette_corr(lat, rmax):
    """Connected correlation of plaquette values at separation r along axis 0."""
    p = lat.G.retr(lat.plaquette_field(0, 1))
    pm = p.mean()
    return [float(np.mean(p * np.roll(p, -r, axis=0)) - pm * pm) for r in range(rmax + 1)]


def loops_run(group, beta, L=32, rmax=5, therm=200, meas=2000, rng=None):
    lat = Lattice(group, (L, L), beta, rng, hot=group is not U1)
    for _ in range(therm):
        lat.sweep()
    W, C = [], []
    for _ in range(meas):
        lat.sweep()
        W.append(lat.wilson_loops(rmax, rmax))
        C.append(plaquette_corr(lat, 4))
    Wm, We = binned_mean(W)
    Cm, Ce = binned_mean(C)
    w = exact_w(group, beta)
    print(f"  {group.name} beta={beta}: W(1,1)={Wm[0, 0]:.4f}+-{We[0, 0]:.4f} exact {w:.4f}")
    return {"beta": beta, "L": L, "rmax": rmax, "meas": meas, "w_exact": w,
            "sigma_exact": float(-np.log(w)),
            "W": Wm.tolist(), "W_err": We.tolist(),
            "plaq_corr": Cm.tolist(), "plaq_corr_err": Ce.tolist()}


def polyakov_run(group, beta, L=4, T=48, therm=500, meas=20000, rng=None):
    lat = Lattice(group, (L, T), beta, rng)
    for _ in range(therm):
        lat.sweep()
    C = []
    for _ in range(meas):
        lat.sweep()
        C.append(lat.polyakov_correlator(space=0, time=1))
    Cm, Ce = binned_mean(C, nbins=40)
    w = exact_w(group, beta)
    t = np.arange(T)
    # normalisation: <P P*> uses the normalised trace, so for SU(2) multiply exact by 1/4
    norm = 1.0 if group is U1 else 0.25
    exact = norm * (w ** (L * t) + w ** (L * (T - t)))
    print(f"  {group.name} beta={beta} L={L}: C(1)={Cm[1]:.4f}+-{Ce[1]:.4f} exact {exact[1]:.4f}")
    return {"beta": beta, "L": L, "T": T, "meas": meas, "w_exact": w,
            "mass_exact": float(-L * np.log(w)),
            "C": Cm.tolist(), "C_err": Ce.tolist(), "C_exact": exact.tolist()}


def main():
    rng = np.random.default_rng(SEED)
    t0 = time.time()
    betas = [0.25, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0, 8.0, 12.0]
    results = {"seed": SEED, "author": "Mutungisa Edgar", "scan": {}, "loops": {}, "polyakov": {}}
    print("Plaquette scan")
    for name, G in [("U1", U1), ("SU2", SU2)]:
        results["scan"][name] = plaquette_scan(G, betas, rng=rng)
    print("Wilson loops and plaquette correlations")
    results["loops"]["U1"] = loops_run(U1, 4.0, rng=rng)
    results["loops"]["SU2"] = loops_run(SU2, 8.0, rng=rng)
    print("Polyakov loop correlators")
    results["polyakov"]["U1"] = polyakov_run(U1, 4.0, rng=rng)
    results["polyakov"]["SU2"] = polyakov_run(SU2, 8.0, rng=rng)
    results["runtime_seconds"] = round(time.time() - t0, 1)
    (OUT / "results_2d.json").write_text(json.dumps(results, indent=1))
    print(f"done in {results['runtime_seconds']} s")


if __name__ == "__main__":
    main()
