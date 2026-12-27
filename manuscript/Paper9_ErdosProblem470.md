# Paper 9: Unconditional Algebraic Constraints on Odd Weird Numbers

> **CORRECTION NOTICE (2026-12-27, author).** This draft's "unconditional" framing is
> **withdrawn**. Theorems 5.1 and 5.2 below are **invalid as proved** (they rely on a
> Bertrand-type step for prime factors, a first-primes assumption on the core support, and
> unproved bounds \(M\gg q^2\), \(K\le30\); §5 also uses a wrong-sign \(E(N)\) formula).
> Theorem 4.1's proof (LaTeX version) is likewise invalid. The \(k\ge21\) prime-factor claim
> encountered in this line of work is **refuted** (Fang; Liddy–Riedl). The critical threshold
> is stated inconsistently below (\(13/7\) in the abstract vs \(17/11\) in the notation
> table) — neither value is endorsed. This manuscript is retained as a historical draft only;
> the live proof effort is the Lean development in `../lean/` (conditional capstone compiled;
> H1+H10 closed; see `../todo.md`). No unconditional resolution of Erdős #470 is claimed here.

## Abstract

We investigate Erdős Problem #470 on the existence of odd weird numbers [1]. By extending the $c$-exceptional framework, we establish a critical threshold $c^* = 13/7 \approx 1.857...$ above which no odd $c$-exceptional number can be abundant. For the remaining dense regime, we introduce the Modular Subset-Sum Projection and an algebraic transition bound to analyze the subset sums of proper divisors. **Correction (2026-12-27): these unconditional claims are withdrawn (see correction notice at the top). Theorems 5.1/5.2 below are invalid as proved. The threshold value is also stated inconsistently in this draft ($13/7$ in the abstract vs $17/11$ in the LaTeX notation table) and neither value is endorsed.**

---

## 1. Introduction

Erdős Problem #470 asks: **do odd weird numbers exist?** A number $n$ is *weird* if it is strictly abundant ($\sigma(n) > 2n$) but not pseudoperfect (no subset of proper divisors sums to $n$). Despite extensive computation showing no odd weird number below $10^{21}$, the problem remains open. 

The primary difficulty in resolving the existence of odd weird numbers lies in the high subset-sum density of their divisors. If an odd number is abundant, its divisors naturally form dense subset sums. Previous literature has relied heavily on computational boundaries or probabilistic heuristics to guess the behavior of these sums. In this paper, we present an algebraic framework (draft claim, withdrawn — see correction notice) suggesting that the properties required for abundance force subset-sum overlap.

The $c$-exceptional framework establishes:
- The *abundancy index* $I(N) = \sigma(N)/N$.
- $N$ is $c$-exceptional if every consecutive prime factor ratio $p_{i+1}/p_i > c$.
- The bound $I(N) \le L_c$ for $c$-exceptional $N$, with $L_c = \prod \frac{q_k}{q_k-1}$ where $q_1 = 3$ and $q_{k+1}$ is the smallest prime $> c \cdot q_k$.

This draft attempted an algebraic resolution by (withdrawn — see correction notice):
1. Determining the critical threshold $c^{\ast}$ where the infinite limit bound $\prod \frac{q_k}{q_k-1}$ drops below 2, eliminating all integers with $\rho_{\min} \ge c^{\ast}$.
2. (Withdrawn) Prime Density Overlap claim for the transition core $Mq$.
3. (Corrected scope) Abundant Expansion Lemma for $\gcd(p,A)=1$ only (see §6.1 correction).

---

## 2. The Critical Value $c^{\ast}$

To constrain the possible structure of odd weird numbers, we first examine numbers whose prime factors are extremely sparse. If the ratio between consecutive prime factors is strictly greater than some constant $c$, the maximum possible abundancy index of the number is strictly bounded by the infinite product $L_c$.

### Theorem 2.1 (The Critical Threshold $c^{\ast}$)

*The function $L_c = \prod_{k=1}^\infty \frac{q_k}{q_k-1}$, with $q_1 = 3$ and $q_{k+1} = \operatorname{nextprime}(c \cdot q_k)$, is a right-continuous step function on $(1, \infty)$ that is strictly decreasing at jump points. There exists a critical threshold $c^{\ast} = 13/7 \approx 1.857...$ such that for all $c \ge c^{\ast}$, $L_c < 2$, and for all $c < c^{\ast}$, $L_c > 2$.*

**Proof.** 
Let us explicitly construct the bounding product $L_c$. We are given $q_1 = 3$. 
The recursive sequence is defined as $q_{k+1} = \min \{ p \in \mathbb{P} \mid p > c \cdot q_k \}$. 
The product $L_c$ represents the absolute maximum abundancy limit as exponents approach infinity:
$$ L_c = \prod_{k=1}^{\infty} \frac{q_k}{q_k - 1} $$
Because the prime gap function is discrete, the sequence $q_k$ (and thus $L_c$) remains constant for intervals of $c$ and changes abruptly at specific rational thresholds. As $c$ increases, the required lower bound $c \cdot q_k$ increases, pushing $q_{k+1}$ to larger primes, which strictly decreases the total product.

Let us evaluate $L_c$ near the threshold $c = 13/7 \approx 1.857$.
For the limit $\lim_{c \to (13/7)^{-}} L_c$, the sequence generates as follows:
- $q_1 = 3$
- $q_2 > c \cdot 3 \approx 5.57 \implies q_2 = 7$
- $q_3 > c \cdot 7 \approx 13 - \delta \implies q_3 = 13$
- $q_4 > c \cdot 13 \approx 24.14 \implies q_4 = 29$
- $q_5 > c \cdot 29 \approx 53.85 \implies q_5 = 59$
- $q_6 > c \cdot 59 \approx 109.57 \implies q_6 = 113$

The sequence is $q = [3, 7, 13, 29, 59, 113, \dots]$.
The product for this sequence evaluates to:
$$ \lim_{c \to (13/7)^{-}} L_c = \left(\frac{3}{2}\right) \left(\frac{7}{6}\right) \left(\frac{13}{12}\right) \left(\frac{29}{28}\right) \left(\frac{59}{58}\right) \left(\frac{113}{112}\right) \cdots \approx 2.014 > 2 $$

Now, consider exactly $c = 13/7$.
The sequence generates as follows:
- $q_1 = 3$
- $q_2 > c \cdot 3 = 5.57 \implies q_2 = 7$
- $q_3 > c \cdot 7 = 13 \implies q_3 = 17$ (The strict inequality requires $q_3 > 13$, so it jumps to the next prime, 17).
- $q_4 > c \cdot 17 = 31.57 \implies q_4 = 37$
- $q_5 > c \cdot 37 = 68.71 \implies q_5 = 71$

The sequence is $q = [3, 7, 17, 37, 71, \dots]$.
The product for this sequence evaluates to:
$$ L_{13/7} = \left(\frac{3}{2}\right) \left(\frac{7}{6}\right) \left(\frac{17}{16}\right) \left(\frac{37}{36}\right) \left(\frac{71}{70}\right) \cdots \approx 1.938 < 2 $$

Because $L_c$ drops strictly below 2 at this exact point, we define $c^{\ast} = 13/7$ as the infimum of $c$ for which $L_c < 2$. For any $c \ge c^{\ast}$, the sequence will be bounded above by the $c^{\ast}$ sequence, and thus $L_c \le L_{c^{\ast}} < 2$. ∎

---

## 3. No Abundant $c$-Exceptional Numbers for $c > c^{\ast}$

### Theorem 3.1

*Let $c > c^{\ast} \approx 1.857$. If $N$ is an odd $c$-exceptional number, then $I(N) < 2$ ($N$ is deficient).*

**Proof.** 
An odd integer $N$ is defined as $c$-exceptional if, when its prime factors are ordered $p_1 < p_2 < \dots < p_k$, every consecutive ratio satisfies $p_{i+1}/p_i > c$. 
This theoretical maximum abundancy is bounded by the infinite product limit over the sequence $q_k$:
$$ I(N) = \prod_{i=1}^k \frac{p_i^{a_i+1}-1}{p_i^{a_i}(p_i-1)} < \prod_{i=1}^k \frac{p_i}{p_i-1} \le \prod_{i=1}^k \frac{q_i}{q_i-1} \le L_c $$
Since we assumed $c > c^{\ast}$, we know by Theorem 2.1 that $L_c < L_{c^{\ast}} < 2$.
Therefore, $I(N) < 2$. Any odd number that is $c$-exceptional for a constant greater than $13/7$ is mathematically guaranteed to be deficient, and therefore cannot be a weird number. ∎

This eliminates the entire regime of potential odd weird numbers. For an odd weird number to exist, its prime factors must be tightly packed, violating the $c$-exceptional sparsity. We must now address this densely packed regime.

---

## 4. The Dense Regime Requirement

**Correction (2026-12-27).** The $k\ge21$ minimum-prime-factor claim for odd weird numbers is
**refuted** (Fang; Liddy–Riedl) and is withdrawn. The Minkowski-overlap argument in this
section is also invalid as stated: $S_{new}=S+p\cdot S$ presumes disjointness/independence
of the two blocks that does not hold in general, and the overlap condition is asserted,
not proved, for general cores. No valid dense-regime argument is substituted here; see
correction notice and `../lean/`.

---

## 5. Prime Density Overlap and Core Contiguity

### 5.1 Theorem (Core Contiguity in the Dense Regime) — WITHDRAWN

*Statement withdrawn 2026-12-27.* The earlier proof is invalid: (i) it applies Bertrand's
Postulate to consecutive *support* primes of the core, which need not be consecutive
primes; (ii) the $k\ge21$ dense-regime hypothesis does not yield the claimed growth
control (and related $k\ge21$ lower-bound claims are refuted — Fang; Liddy–Riedl);
(iii) the overlap/gap-preservation step assumes the two-gap condition without proof.

### 5.2 Theorem (The Transition Overlap) — WITHDRAWN

*Statement withdrawn 2026-12-27.* The earlier proof is invalid: (i) $M \gg q^2$ is asserted
without proof; (ii) $K\le30$ is unproved; (iii) the excess bookkeeping is incorrect as
written ($E(N)=q(\sigma(M)-2M)+\sigma(M)$ in §6.1's notation, not the form used here);
(iv) it depends on Theorem 5.1. See correction notice at the top.

---

## 6. The Abundant Expansion Lemma

### 6.1 Theorem (The Abundant Expansion Lemma)
*If $A$ is a pseudoperfect abundant number and $\gcd(p,A)=1$, then $N=A\cdot p$ is pseudoperfect. (Correction 2026-12-27: as originally stated "for any prime $p$" the construction may reuse divisors when $p\mid A$; disjointness in the proof below requires $\gcd(p,A)=1$. The $p\mid A$ case is not proved by this argument.)*

**Proof.** 
Assume $A$ is a pseudoperfect abundant number. By definition, its target excess $E(A) = \sigma(A) - 2A$ can be formed by a subset of its proper divisors, $T \subset D_{prop}(A)$, such that $\Sigma T = E(A)$.
Let $N = A \cdot p$ for some prime $p$. The target excess of $N$ is:
$$ E(N) = \sigma(Ap) - 2Ap = \sigma(A)(p+1) - 2Ap = p(\sigma(A) - 2A) + \sigma(A) = p E(A) + \sigma(A) $$
We can construct $E(N)$ using the divisors of $N$ as follows:
1. Use the scaled proper divisors $p \cdot T$ to form $p E(A)$. Since $T \subset D_{prop}(A)$, $p \cdot T$ are valid proper divisors of $N$.
2. Use the set of all divisors of $A$, denoted $D(A)$. Since $A$ is a proper divisor of $N = Ap$, $D(A) \subset D_{prop}(N)$. The sum of $D(A)$ is exactly $\sigma(A)$.

The set of scaled divisors $p \cdot T$ and the set of unscaled divisors $D(A)$ are strictly disjoint. Thus, their union forms a valid subset sum of $D_{prop}(N)$:
$$ \Sigma (p \cdot T \cup D(A)) = p E(A) + \sigma(A) = E(N) $$
Under the correction above ($\gcd(p,A)=1$), expanding an already pseudoperfect number by $p$ preserves pseudoperfectness by this construction. ∎



## 7. Conclusion

Odd weird numbers are **not** shown to be impossible by this draft: the unconditional
claims of §§4–5 are withdrawn above (see correction notice). What remains is the
$c$-exceptional framework of §§1–3 (with the threshold-value inconsistency noted) and the
$\gcd(p,A)=1$ case of Theorem 6.1. The live proof effort for Erdős #470 is the Lean
development in `../lean/` (conditional capstone compiled; H1 and H10 fully proved;
remaining hypotheses are named residuals). No unconditional resolution is claimed here.

## References

[1] Benkoski, S. J., & Erdős, P. (1974). *On weird and pseudoperfect numbers*. Mathematics of Computation, 28(126), 617-623.

[2] Stewart, B. M. (1954). *Sums of distinct divisors*. American Journal of Mathematics, 76(4), 779-785.

[3] Mertens, F. (1874). *Ein Beitrag zur analytischen Zahlentheorie*. Journal für die reine und angewandte Mathematik, 78, 46-62.

[4] Rosser, J. B., & Schoenfeld, L. (1962). *Approximate formulas for some functions of prime numbers*. Illinois Journal of Mathematics, 6(1), 64-94.