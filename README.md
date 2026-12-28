# Lean 4 Proof of Ballantine–Beck–Merca Conjecture 1 (ii) (`arXiv:2408.13346`)

This repository contains a standalone, Mathlib-only Lean 4 (`v4.36.0`) proof of **Conjecture 1 (ii)** from:

> Cristina Ballantine, George Beck, and Mircea Merca, *Partitions and elementary symmetric polynomials - an experimental approach*, [arXiv:2408.13346](https://arxiv.org/abs/2408.13346) (2024).

## Statement

For an integer partition $\lambda$ of $n$, let $\mathrm{pre}_3(\lambda)$ be the multiset of all products of three parts of $\lambda$ taken from distinct positions (the monomials of the elementary symmetric polynomial $e_3$ evaluated at the parts of $\lambda$). Let:

- $o_3(n)$ (`oddCount 3 n`) be the number of distinct multisets in $\mathrm{pre}_3(\mathcal{P}(n))$ whose elements are all odd;
- $d_3(n)$ (`distinctCount 3 n`) be the number of distinct multisets in $\mathrm{pre}_3(\mathcal{P}(n))$ whose elements are pairwise distinct (`Nodup`).

**Theorem (`Arxiv2408_13346.oddCount_three_ge_distinctCount_three`):** For every $n \ge 21$,
$$d_3(n) \le o_3(n).$$

The statement and definitions are adapted under Apache-2.0 from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2408.13346/PartitionsElementarySymmetric.lean) (renaming namespace `Arxiv.«2408.13346»` to canonical ASCII `Arxiv2408_13346`).

## Proof Overview

The proof in [`BallantineBeckMerca/Proof.lean`](BallantineBeckMerca/Proof.lean) is completely self-contained, sorry-free, uses no `native_decide` (`Lean.ofReduceBool`), and depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Lower bound $q(n - 2) \le o_3(n)$:** Proves $\mathrm{pre}_3$ is injective on partitions containing at least two parts equal to $1$, yielding $q(n - 2) \le o_3(n)$ via Euler's partition theorem (`Nat.Partition.card_odds_eq_card_distincts`).
2. **Exact upper-bound bijection:** Proves $1 + p_3(n) = \#\{p \in \mathrm{distincts}(n) \mid |p| \le 3\}$ for all $n \ge 3$, eliminating the length-$\le 3$ additive error term completely, and sets up composite-set avoidance $q_{\mathrm{avoid}}(A, n)$ and subset-sum convolution histograms.
3. **Asymptotic range ($n \ge 463$):** Proves the odd-divisor recurrence $n q(n) = \sum_{m=1}^n \sigma_{\mathrm{odd}}(m) q(n - m)$, super-quadratic growth $(n + 1)^2 E \le 24 q(n)$ for $n \ge 667$, the uniform ratio bound $23 q(n + 1) \le 24 q(n)$ for $n \ge 418$, and the forbidden-4-tuple ($ad = bc$) avoidance bound over $A_8 = \{1, 2, 3, 4, 6, 8, 9, 12\}$.
4. **Certified $q(0\dots 840)$:** Derives the exact natural-number pentagonal recurrence for $q(n)$ from Mathlib's Glaisher and pentagonal power-series theorems and certifies an LSB-first 4-way lookup tree in the Lean kernel.
5. **Medium range ($60 \le n \le 462$):** Certifies $q_{\mathrm{avoid}}(A_{12}, n)$ for $A_{12} = \{1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18\}$ via balanced binary convolution trees, proving the upper bound is $\le q(n - 2) \le o_3(n)$.
6. **Small range ($21 \le n \le 59$):** Certifies 39 pre-sorted disjoint odd-partition witness lists in the Lean kernel alongside the avoidance upper bound and exact strict-partition counts for $n \in \{21, 22, 23, 24, 26, 28\}$.

## Verification

```bash
lake exe cache get
lake build Challenge Solution
```

The repository includes [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml), and a GitHub Actions workflow running Palomar's official preflight pipeline.
