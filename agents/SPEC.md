# Specification

Definitions and statements of all results, without proofs. Replace the example below with your own.

## Example

**Definition 1 (problem).** A problem $P = (X, U, f, Z, \ell, V_f, X_f)$ consists of sets $X$ and $U$ of states and inputs, dynamics $f : X \times U \to X$, a constraint set ${Z \subseteq X \times U},$ a stage cost $\ell : X \times U \to \mathbb{R}$, a terminal cost $V_f : X \to \mathbb{R}$ and a terminal set $X_f \subseteq X$.

**Definition 2 (plans and optimal values).** For $N \ge 0$, a state $x \in X$ and a plan $\mathbf{u} = (u_0, \dots, u_{N-1}) \in U^N$, the predicted states are $\varphi_0(x, \mathbf{u}) = x$ and $\varphi_{i+1}(x, \mathbf{u}) = f(\varphi_i(x, \mathbf{u}), u_i)$. The plan is admissible at $x$, written $\mathbf{u} \in A_N(x)$, if $(\varphi_i(x, \mathbf{u}), u_i) \in Z$ for $0 \le i \le N-1$ and $\varphi_N(x, \mathbf{u}) \in X_f$. Its cost is
$$J_N(x, \mathbf{u}) = V_f(\varphi_N(x, \mathbf{u})) + \sum_{i=0}^{N-1} \ell(\varphi_i(x, \mathbf{u}), u_i),$$
and the optimal value is $V_N(x) = \inf_{\mathbf{u} \in A_N(x)} J_N(x, \mathbf{u}) \in [-\infty, +\infty]$, with $\inf \emptyset = +\infty$.

**Definition 3 (reached states).** $R = \{ f(x, u) : (x, u) \in Z \}$ is the set of states that an admissible transition reaches.

**Definition 4 (shift property).** Let $N \ge 1$. The shift property $S_N$ holds if for all $x \in X$, $\mathbf{u} \in A_N(x)$ and $\delta > 0$ some $\mathbf{v} \in A_N(f(x, u_0))$ satisfies
$$J_N(f(x, u_0), \mathbf{v}) \le J_N(x, \mathbf{u}) - \ell(x, u_0) + \delta.$$

**Theorem 1.** For every $N \ge 1$, $S_N$ holds if and only if $V_N(y) \le V_{N-1}(y)$ for every $y \in R$.
