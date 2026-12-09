"""Four-dimensional SU(2) lattice gauge theory: average plaquette against beta.

Author: Mutungisa Edgar, Kabale University

Writes results/results_4d.json. The aim is a contrast with two dimensions: in 2D the average
plaquette equals the single-plaquette value w(beta) = I2(beta)/I1(beta) exactly, while in 4D the
plaquettes interact. At small beta (strong coupling) the leading term of the strong-coupling
expansion is still w(beta) (KNOWN, Gattringer and Lang 2010, Ch. 3); the departure at larger beta
is what the data show. This is numerical evidence only.
"""
import json
import time
from pathlib import Path

import numpy as np
from scipy.special import iv

from lattice import Lattice, SU2, binned_mean

OUT = Path(__file__).parent / "results"
OUT.mkdir(exist_ok=True)
SEED = 4041


def main(L=8, therm=100, meas=200):
    rng = np.random.default_rng(SEED)
    t0 = time.time()
    rows = []
    for beta in [0.5, 1.0, 1.5, 1.75, 2.0, 2.25, 2.5, 2.75, 3.0, 3.5, 4.0]:
        lat = Lattice(SU2, (L,) * 4, beta, rng)
        for _ in range(therm):
            lat.sweep()
        s = []
        for _ in range(meas):
            lat.sweep()
            s.append(lat.mean_plaquette())
        m, e = binned_mean(s)
        w = float(iv(2, beta) / iv(1, beta))
        rows.append({"beta": beta, "mc": float(m), "err": float(e), "w_single_plaquette": w})
        print(f"beta={beta:4.2f} <P>={m:.4f}+-{e:.4f}  single plaquette {w:.4f}", flush=True)
    out = {"seed": SEED, "author": "Mutungisa Edgar", "L": L, "therm": therm, "meas": meas,
           "rows": rows, "runtime_seconds": round(time.time() - t0, 1)}
    (OUT / "results_4d.json").write_text(json.dumps(out, indent=1))
    print("done", out["runtime_seconds"], "s")


if __name__ == "__main__":
    main()
