# Erdős Problem #293 — 100% Pure-Mathlib Lean 4 Formalization (`v4.33.1`)

Self-contained, zero-`sorry`, 100% pure-Mathlib Lean 4 formalization of **Erdős Problem #293** (`JSP-000249`, Erdős–Graham 1980, p. 35) on the growth of the smallest missing denominator $v(k) = \min\{m > 1 : m \notin D_k\}$ in $k$-term distinct unit-fraction representations of $1$.

## Key Innovation: Prime-Free Self-Dual Bracketed Divisor Tower

Replaces Vose's (1985) prime-indexed divisor sequence with a closed-form, prime-free, $3$-coprime divisor tower $M_K = R_K L_K^2$ built purely from $A_m = 4^m$ and $B_m = 4^m + 1 \equiv 2 \pmod 3$, proving in pure natural-number polynomial arithmetic:

- `Erdos293.not_three_dvd_voseM`: $3 \nmid M_K$ and $M_K \ge 2^{8K^2}$ for all $K \ge 0$.
- `Erdos293.vose_divisor_sum`: Every $0 \le x < M_K$ ($K \ge 1$) is a sum of at most $20K + 9$ strictly decreasing proper divisors of $M_K$.
- `Erdos293.voseEgyptianBound`: Vose's $O(\sqrt{\log b})$ short Egyptian-fraction theorem.
- `Erdos293.occurs_mono`: Monotonicity $D_k \subseteq D_{k+1}$ for all $k \ge 2$ (van Doorn & Tang 2026, Lemma 2.1).
- `Erdos293.vanDoornTangLowerBound`: Uniform quadratic-exponential lower bound $\exists c > 0,\, \forall k \ge 1,\, v(k) \ge e^{c k^2}$ (van Doorn & Tang, *Math. Proc. Cambridge Philos. Soc.* 181 (2026), 1221–1229, Theorem 1.1).
- `Erdos293.superFactorialGrowth`: Eventual super-factorial lower bound $\forall C > 0,\, v(k) > C \cdot k!$ eventually.
- `Erdos293.sylvesterUpperBound`: Classical Curtiss–Sylvester upper bound $\forall k \ge 1,\, v(k) \le 1 + k^{2^{k-1}}$.
- `Submission.solution`: Combined root entrypoint (`Erdos293.erdos_293_pure_mathlib_resolution`).

## Toolchain & Verification Hygiene

- **Toolchain**: `leanprover/lean4:v4.33.1`
- **Sole Dependency**: `mathlib` at `0df444a360eaa60ab8c11dca51a86af692955474` (zero external / `OAI` dependencies)
- **Axioms**: `[propext, Classical.choice, Quot.sound]`
