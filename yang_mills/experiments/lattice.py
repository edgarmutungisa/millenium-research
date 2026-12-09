"""Monte Carlo simulation of pure lattice gauge theory with the Wilson action.

Author: Mutungisa Edgar

Gauge groups: U(1) and SU(2), on a periodic hypercubic lattice of any dimension d >= 2.
Update: exact heat bath (von Mises sampling for U(1); Kennedy-Pendleton for SU(2)),
applied on a checkerboard so that all links updated together are independent.

Conventions (standard, see Gattringer and Lang 2010, Ch. 2-4):
  U(1):  link U = exp(i theta),  action S = -beta * sum_p Re U_p
  SU(2): link U = a0 + i a.sigma stored as a unit quaternion (a0, a1, a2, a3),
         action S = -beta * sum_p (1/2) Re Tr U_p
  Plaquette U_p = U_mu(x) U_nu(x+mu) U_mu(x+nu)^dagger U_nu(x)^dagger.

Simulation results are numerical evidence only, never proof.
"""
import numpy as np


# ---------------------------------------------------------------- SU(2) algebra
# A quaternion array has shape (..., 4); component 0 equals (1/2) Tr U.

def qmul(a, b):
    """Product of SU(2) elements stored as quaternions (a0 + i a.sigma)."""
    a0, av = a[..., :1], a[..., 1:]
    b0, bv = b[..., :1], b[..., 1:]
    scalar = a0 * b0 - np.sum(av * bv, axis=-1, keepdims=True)
    vector = a0 * bv + b0 * av - np.cross(av, bv)
    return np.concatenate([scalar, vector], axis=-1)


def qdag(a):
    """Hermitian conjugate (= inverse) of an SU(2) quaternion."""
    out = a.copy()
    out[..., 1:] *= -1
    return out


# ---------------------------------------------------------------- group backends

class U1:
    name = "U(1)"

    @staticmethod
    def identity(shape):
        return np.zeros(shape)

    @staticmethod
    def random(shape, rng):
        return rng.uniform(-np.pi, np.pi, shape)

    mul = staticmethod(lambda a, b: a + b)
    dag = staticmethod(lambda a: -a)

    @staticmethod
    def retr(a):
        """Re of the normalised trace: cos(theta)."""
        return np.cos(a)

    @staticmethod
    def as_complex(a):
        return np.exp(1j * a)

    @staticmethod
    def heatbath(staple_sum, beta, rng):
        """Sample theta with density exp(beta Re(e^{i theta} A)), A = complex staple sum."""
        r, phi = np.abs(staple_sum), np.angle(staple_sum)
        psi = rng.vonmises(0.0, beta * r)
        return np.angle(np.exp(1j * (psi - phi)))

    @staticmethod
    def zero_staple(shape):
        return np.zeros(shape, dtype=complex)


class SU2:
    name = "SU(2)"

    @staticmethod
    def identity(shape):
        out = np.zeros(shape + (4,))
        out[..., 0] = 1.0
        return out

    @staticmethod
    def random(shape, rng):
        v = rng.normal(size=shape + (4,))
        return v / np.linalg.norm(v, axis=-1, keepdims=True)

    mul = staticmethod(qmul)
    dag = staticmethod(qdag)

    @staticmethod
    def retr(a):
        """(1/2) Re Tr U = a0."""
        return a[..., 0]

    as_complex = None

    @staticmethod
    def heatbath(staple_sum, beta, rng):
        """Sample U with density exp((beta/2) Re Tr(U A)) dU (Haar).

        A sum of SU(2) matrices is k V with V in SU(2) and k = |A|. Writing X = U V, the weight
        is exp(beta k x0) times Haar, so x0 has density sqrt(1 - x0^2) exp(a x0), a = beta k
        (Kennedy and Pendleton 1985). Then U = X V^dagger.
        """
        k = np.linalg.norm(staple_sum, axis=-1)
        k_safe = np.where(k > 1e-12, k, 1.0)
        V = staple_sum / k_safe[..., None]
        a = beta * k
        n = a.size
        a_flat = a.ravel()
        x0 = np.empty(n)
        todo = np.arange(n)
        small = a_flat < 1e-8
        x0[small] = _haar_x0(small.sum(), rng)      # beta*k = 0: plain Haar measure
        todo = todo[~small]
        for _ in range(10000):
            if todo.size == 0:
                break
            aa = a_flat[todo]
            r1 = 1.0 - rng.random(todo.size)
            r2 = rng.random(todo.size)
            r3 = 1.0 - rng.random(todo.size)
            r4 = rng.random(todo.size)
            lam2 = -(np.log(r1) + np.cos(2 * np.pi * r2) ** 2 * np.log(r3)) / (2 * aa)
            ok = r4 ** 2 <= 1.0 - lam2
            x0[todo[ok]] = 1.0 - 2.0 * lam2[ok]
            todo = todo[~ok]
        if todo.size:
            raise RuntimeError("heat bath did not converge")
        x0 = x0.reshape(a.shape)
        direction = rng.normal(size=a.shape + (3,))
        direction /= np.linalg.norm(direction, axis=-1, keepdims=True)
        X = np.concatenate([x0[..., None],
                            np.sqrt(np.clip(1 - x0 ** 2, 0, None))[..., None] * direction], axis=-1)
        U = qmul(X, qdag(V))
        # where the staple vanished, X is already Haar distributed
        return np.where(small.reshape(a.shape)[..., None], X, U)

    @staticmethod
    def zero_staple(shape):
        return np.zeros(shape + (4,))


def _haar_x0(n, rng):
    v = rng.normal(size=(n, 4))
    return v[:, 0] / np.linalg.norm(v, axis=-1)


GROUPS = {"U1": U1, "SU2": SU2}


# ---------------------------------------------------------------- lattice

class Lattice:
    """Periodic lattice of shape `dims`, with one group element per link."""

    def __init__(self, group, dims, beta, rng, hot=True):
        self.G, self.dims, self.beta, self.rng = group, tuple(dims), beta, rng
        self.d = len(dims)
        if any(n % 2 for n in dims):
            raise ValueError("checkerboard update needs even extents")
        make = group.random if hot else group.identity
        self.U = [make(self.dims, rng) if hot else make(self.dims) for _ in range(self.d)]
        grid = np.indices(self.dims).sum(axis=0)
        self.parity = [grid % 2 == 0, grid % 2 == 1]

    # shift(a, mu, +1) returns the field evaluated at x + mu
    def shift(self, a, mu, step=1):
        return np.roll(a, -step, axis=mu)

    def staple(self, mu):
        """Sum over nu != mu of the two staples, so that the local action is beta Re tr(U_mu(x) A)."""
        G, U = self.G, self.U
        A = G.zero_staple(self.dims)
        for nu in range(self.d):
            if nu == mu:
                continue
            up = G.mul(G.mul(self.shift(U[nu], mu), G.dag(self.shift(U[mu], nu))), G.dag(U[nu]))
            U_nu_down = self.shift(U[nu], nu, -1)                      # U_nu(x - nu)
            down = G.mul(G.mul(G.dag(self.shift(U_nu_down, mu)),       # U_nu(x + mu - nu)^dag
                               G.dag(self.shift(U[mu], nu, -1))),      # U_mu(x - nu)^dag
                         U_nu_down)
            if G is U1:
                A = A + np.exp(1j * up) + np.exp(1j * down)
            else:
                A = A + up + down
        return A

    def sweep(self):
        """One heat-bath sweep over every link."""
        for mu in range(self.d):
            for mask in self.parity:
                A = self.staple(mu)
                new = self.G.heatbath(A[mask], self.beta, self.rng)
                self.U[mu][mask] = new

    # ------------------------------------------------------------ observables

    def plaquette_field(self, mu, nu):
        G, U = self.G, self.U
        return G.mul(G.mul(U[mu], self.shift(U[nu], mu)),
                     G.mul(G.dag(self.shift(U[mu], nu)), G.dag(U[nu])))

    def mean_plaquette(self):
        """Average of (1/N) Re Tr U_p over all plaquettes."""
        vals = [self.G.retr(self.plaquette_field(mu, nu)).mean()
                for mu in range(self.d) for nu in range(mu + 1, self.d)]
        return float(np.mean(vals))

    def line(self, mu, length):
        """Product of `length` consecutive mu-links starting at every site."""
        G = self.G
        out = self.U[mu].copy()
        for s in range(1, length):
            out = G.mul(out, self.shift(self.U[mu], mu, s))
        return out

    def wilson_loops(self, rmax, tmax, mu=0, nu=1):
        """W[r-1, t-1] = < (1/N) Re Tr of the r x t loop in the (mu, nu) plane >."""
        G = self.G
        W = np.zeros((rmax, tmax))
        for r in range(1, rmax + 1):
            bottom = self.line(mu, r)
            for t in range(1, tmax + 1):
                side = self.line(nu, t)
                top = self.shift(bottom, nu, t)
                right = self.shift(side, mu, r)
                loop = G.mul(G.mul(bottom, right), G.mul(G.dag(top), G.dag(side)))
                W[r - 1, t - 1] = G.retr(loop).mean()
        return W

    def polyakov_correlator(self, space=0, time=1):
        """C(t) = < P(t0) P(t0+t)^* >, P = normalised trace of the loop winding the `space` axis.

        Only for d = 2. For SU(2) the trace is real, so C(t) = <(1/2)Tr P (1/2)Tr P>.
        """
        G = self.G
        P = self.line(space, self.dims[space])        # winding loop at every site
        P = np.take(P, 0, axis=space)                  # one per time slice
        T = self.dims[time]
        if G is U1:
            p = np.exp(1j * P)
            return np.array([np.mean(p * np.conj(np.roll(p, -t))).real for t in range(T)])
        p = G.retr(P)
        return np.array([np.mean(p * np.roll(p, -t)) for t in range(T)])


# ---------------------------------------------------------------- statistics

def binned_mean(samples, nbins=20):
    """Mean and binned standard error, which allows for autocorrelation between sweeps."""
    x = np.asarray(samples)
    n = len(x) // nbins * nbins
    bins = x[:n].reshape(nbins, -1, *x.shape[1:]).mean(axis=1)
    return bins.mean(axis=0), bins.std(axis=0, ddof=1) / np.sqrt(nbins)
