# Universal Finite Habiro Identities and Peter Bala's Conjectures for OEIS A207569

Lean 4 formalization and companion paper proving Peter Bala's three generating-function
conjectures (December 4, 2020 and January 29, 2021) for
[OEIS A207569](https://oeis.org/A207569) (introduced by Paul D. Hanna on February 18, 2012) and
his companion January 28, 2021 exponential-generating-function conjecture for
[OEIS A215066](https://oeis.org/A215066).

## Main Results

- **Universal odd-cyclotomic Habiro identity and telescopings** (`odd_habiro_identity`,
  `weighted_inv_habiro_telescoping`, `mock_theta_phi_telescoping`): exact all-$N$ finite identity
  for $G_{0,N}(q) - G_{1,2N+1}(q)$ over any commutative ring $R$ and $q \in R^\times$ with
  explicit $\prod_{k=1}^{N+1} (q^{2k-1} - 1)$ remainder, together with finite telescopings linking
  $G_3$ to $G_1$ and $G_4$ to $G_0$.
- **Universal two-parameter finite unimodal-rank Habiro duality** (`unimodal_habiro_duality`,
  `bopr_rank_parity_finite_duality`, `bala_g1_eq_g2_finite`): exact all-$N$ finite duality over
  any commutative ring $R$ and $x, p \in R^\times$ with explicit $\prod_{k=1}^{N+1} (1 + x p^k)$
  remainder, specializing to a finite Habiro form of Bryson--Ono--Pitman--Rhoades rank-parity
  duality at $x = -1$ and to $G_1 - G_2$ at $(x, p) = (1, -q)$.
- **Root-of-unity evaluations and Bala's conjectures** (`five_series_eq_at_odd_root_of_unity`,
  `three_series_eq_at_doubly_even_root_of_unity`, `bala_conjectures_formal_int`,
  `bala_a207569_conjectures`, `bala_a215066_egf_conjecture`): coincidence of $G_0, \ldots, G_4$ at
  odd roots of unity and of $G_1, G_2, G_3$ at doubly-even roots satisfying $q^{2M} = -1$, plus
  unconditional proofs of all three A207569 conjectures in $\mathbb{Z}[[X]]$ and $\mathbb{Q}[[X]]$
  and the A215066 exponential-generating-function conjecture in $\mathbb{Q}[[t]]$.
- **False theta series, Stirling bridge, Euler recurrence, and congruences**
  (`rogers_mod24_false_theta`, `a207569_stirling_bridge`, `eulerMod24_recurrence`,
  `a215066_shifted_gauss_and_totient`, `a207569_and_a215066_initial_values`): modulus-$24$ Rogers
  pentagonal false-theta expansion of $2 G_3(u^{-1})$ for $|u| < 1$, bidirectional Stirling
  transformation between A207569 and A215066, modulus-$24$ Euler coefficient recurrence, shifted
  Gauss and sharp Euler-totient congruences for A215066 (after Zarelua and Kallat), and certified
  initial values.

## Repository Layout

- `OeisA207569.lean` -- self-contained Lean 4 proof (26 definitions and 16 exported theorems).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- statement/solution comparator harness.
- `paper/oeis_a207569.tex`, `paper/oeis_a207569.pdf` -- companion 12-page AMS LaTeX paper.
- `formalization.yaml` -- formalization metadata and theorem alignment.

## Building

```bash
lake exe cache get
lake build
```

All exported theorems depend only on the standard Lean axioms `propext`, `Classical.choice`, and
`Quot.sound`. Licensed under Apache-2.0.
