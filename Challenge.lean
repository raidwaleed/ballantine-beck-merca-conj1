/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

/-!
# Challenge Statement: Conjecture 1 (ii) of Ballantine–Beck–Merca (arXiv:2408.13346)

This standalone challenge module imports only `Mathlib` and states Conjecture 1 (ii) of
Cristina Ballantine, George Beck, and Mircea Merca, *Partitions and elementary symmetric
polynomials - an experimental approach* (arXiv:2408.13346), adapted from
`google-deepmind/formal-conjectures` (`FormalConjectures/Arxiv/2408.13346/PartitionsElementarySymmetric.lean`):

For every integer $n \ge 21$, $o_3(n) \ge d_3(n)$, where $\mathrm{pre}_3(\lambda)$ is the
multiset of products of three parts of a partition $\lambda$ chosen from distinct positions,
$o_3(n)$ counts the distinct multisets in $\mathrm{pre}_3(\mathcal{P}(n))$ whose elements are
all odd, and $d_3(n)$ counts the distinct multisets in $\mathrm{pre}_3(\mathcal{P}(n))$ whose
elements are pairwise distinct (`Nodup`).
-/

@[expose] public section

namespace Arxiv2408_13346

/-- $\mathrm{pre}_j(\lambda)$: the multiset of products of $j$ parts of $\lambda$ chosen at
distinct positions, that is, the monomials of $e_j$ evaluated at the parts of $\lambda$. -/
def pre (j : ℕ) {n : ℕ} (p : Nat.Partition n) : Multiset ℕ :=
  (p.parts.powersetCard j).map Multiset.prod

/-- $o_j(n)$: the number of elements of $\mathrm{pre}_j(\mathcal P(n))$ with only odd parts. -/
noncomputable def oddCount (j n : ℕ) : ℕ :=
  {m : Multiset ℕ | (∃ p : Nat.Partition n, pre j p = m) ∧ ∀ x ∈ m, Odd x}.ncard

/-- $d_j(n)$: the number of elements of $\mathrm{pre}_j(\mathcal P(n))$ with distinct parts. -/
noncomputable def distinctCount (j n : ℕ) : ℕ :=
  {m : Multiset ℕ | (∃ p : Nat.Partition n, pre j p = m) ∧ m.Nodup}.ncard

/-- **Conjecture 1 (ii).** $o_3(n) \ge d_3(n)$ for $n \ge 21$. -/
theorem oddCount_three_ge_distinctCount_three (n : ℕ) (hn : 21 ≤ n) :
    distinctCount 3 n ≤ oddCount 3 n := by
  sorry

end Arxiv2408_13346
