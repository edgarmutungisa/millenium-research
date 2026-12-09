"""Diagnose the U(1) anomaly at beta = 12: topological freezing after a hot start.

Author: Mutungisa Edgar, Kabale University

On a 2D torus the U(1) plaquette angles (taken in (-pi, pi]) sum to 2 pi Q for an integer Q,
the topological charge. At large beta a local update almost never changes Q, so a random start
can stay in a sector Q != 0. There every plaquette angle is shifted by about 2 pi Q / V, and the
plaquette average is lowered to about w cos(2 pi Q / V). Writes results/topology_check.json.
"""
import json
from pathlib import Path

import numpy as np
from scipy.special import iv

from lattice import Lattice, U1, binned_mean


def charge(lat):
    th = np.angle(np.exp(1j * lat.plaquette_field(0, 1)))
    return float(th.sum() / (2 * np.pi))


def main(beta=12.0, L=32):
    exact = float(iv(1, beta) / iv(0, beta))
    out = {"author": "Mutungisa Edgar", "beta": beta, "L": L, "exact": exact, "runs": []}
    for hot in (True, False):
        rng = np.random.default_rng(7)
        lat = Lattice(U1, (L, L), beta, rng, hot=hot)
        for _ in range(100):
            lat.sweep()
        s, q = [], []
        for _ in range(400):
            lat.sweep()
            s.append(lat.mean_plaquette())
            q.append(charge(lat))
        m, e = binned_mean(s)
        Q = int(round(np.mean(q)))
        out["runs"].append({"start": "hot" if hot else "cold", "mean": float(m), "err": float(e),
                            "Q_min": min(q), "Q_max": max(q),
                            "predicted_in_sector": exact * float(np.cos(2 * np.pi * Q / L ** 2))})
        print(out["runs"][-1])
    Path(__file__).parent.joinpath("results", "topology_check.json").write_text(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
