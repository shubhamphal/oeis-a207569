module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace OeisA207569

def oddHabiroTerm {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) : R :=
  ∏ k ∈ Finset.range n, ((q : R) ^ (2 * k + 1) - 1)

def altInvHabiroTerm {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) : R :=
  (-1 : R) ^ n * ∏ k ∈ Finset.range n, (1 + (-(q⁻¹ : Rˣ) : R) ^ (k + 1))

def oddHabiroRemainder {R : Type*} [CommRing R] (q : Rˣ) (N : ℕ) : R :=
  (∏ k ∈ Finset.range (N + 1), ((q : R) ^ (2 * k + 1) - 1)) *
    ∑ j ∈ Finset.range (N + 1),
      ((q⁻¹ : Rˣ) : R) ^ ((j + 1) * (2 * N + 1)) *
        ∏ r ∈ Finset.range j, (1 + (q : R) ^ (2 * (r + 1)))

def squaredHabiroTerm {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) : R :=
  (-1 : R) ^ n * (q : R) ^ (n + 1) *
    ∏ k ∈ Finset.range n, (1 + (-1 : R) ^ (k + 1) * (q : R) ^ (k + 1)) ^ 2

def weightedInvHabiroTerm {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) : R :=
  ((q⁻¹ : Rˣ) : R) ^ (n + 1) *
    ∏ k ∈ Finset.range n, (1 + (-1 : R) ^ (k + 1) * ((q⁻¹ : Rˣ) : R) ^ (k + 1))

def mockThetaPhiTerm {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) : R :=
  (q : R) ^ (2 * n + 1) * ∏ k ∈ Finset.range n, ((q : R) ^ (2 * k + 1) - 1)

def unimodalDualLeft {R : Type*} [CommRing R] (x p : Rˣ) (n : ℕ) : R :=
  (-1 : R) ^ n * ((x⁻¹ : Rˣ) : R) ^ (n + 1) *
    ∏ k ∈ Finset.range n, (1 + ((x⁻¹ : Rˣ) : R) * ((p⁻¹ : Rˣ) : R) ^ (k + 1))

def unimodalRankTerm {R : Type*} [CommRing R] (x p : Rˣ) (n : ℕ) : R :=
  (p : R) ^ (n + 1) *
    ∏ k ∈ Finset.range n,
      ((1 + (x : R) * (p : R) ^ (k + 1)) * (1 + ((x⁻¹ : Rˣ) : R) * (p : R) ^ (k + 1)))

def unimodalHabiroRemainder {R : Type*} [CommRing R] (x p : Rˣ) (N : ℕ) : R :=
  ((x⁻¹ : Rˣ) : R) * (∏ k ∈ Finset.range (N + 1), (1 + (x : R) * (p : R) ^ (k + 1))) *
    ∑ k ∈ Finset.range (N + 1),
      (-1 : R) ^ k * ((x⁻¹ : Rˣ) : R) ^ (2 * k) * ((p⁻¹ : Rˣ) : R) ^ (Nat.choose (k + 1) 2) *
        ∏ r ∈ Finset.range (N - k), (1 + ((x⁻¹ : Rˣ) : R) * (p : R) ^ (r + 1))

noncomputable def a207569Int (m : ℕ) : ℤ :=
  PowerSeries.coeff m
    (∑ n ∈ Finset.range (m + 1),
      ∏ k ∈ Finset.range n, ((1 + PowerSeries.X : PowerSeries ℤ) ^ (2 * k + 1) - 1))

noncomputable def a207569 (m : ℕ) : ℚ :=
  PowerSeries.coeff m
    (∑ n ∈ Finset.range (m + 1),
      ∏ k ∈ Finset.range n, ((1 + PowerSeries.X : PowerSeries ℚ) ^ (2 * k + 1) - 1))

noncomputable def balaGf1 (K : ℕ) : PowerSeries ℚ :=
  ∑ n ∈ Finset.range (K + 1),
    (-1 : PowerSeries ℚ) ^ n *
      ∏ k ∈ Finset.range n, (1 + (-(1 + PowerSeries.X : PowerSeries ℚ)⁻¹) ^ (k + 1))

noncomputable def balaGf2 (K : ℕ) : PowerSeries ℚ :=
  ∑ n ∈ Finset.range (K + 1),
    (-1 : PowerSeries ℚ) ^ n * (1 + PowerSeries.X : PowerSeries ℚ) ^ (n + 1) *
      ∏ k ∈ Finset.range n,
        (1 + (-1 : PowerSeries ℚ) ^ (k + 1) *
          (1 + PowerSeries.X : PowerSeries ℚ) ^ (k + 1)) ^ 2

noncomputable def balaGf3 (K : ℕ) : PowerSeries ℚ :=
  PowerSeries.C (1 / 2 : ℚ) *
    (1 + ∑ n ∈ Finset.range (K + 1),
      ((1 + PowerSeries.X : PowerSeries ℚ)⁻¹) ^ (n + 1) *
        ∏ k ∈ Finset.range n,
          (1 + (-1 : PowerSeries ℚ) ^ (k + 1) *
            ((1 + PowerSeries.X : PowerSeries ℚ)⁻¹) ^ (k + 1)))

noncomputable def balaGf4 (K : ℕ) : PowerSeries ℚ :=
  PowerSeries.C (1 / 2 : ℚ) *
    (1 + ∑ n ∈ Finset.range (K + 1),
      (1 + PowerSeries.X : PowerSeries ℚ) ^ (2 * n + 1) *
        ∏ k ∈ Finset.range n, ((1 + PowerSeries.X : PowerSeries ℚ) ^ (2 * k + 1) - 1))

noncomputable def a215066 (m : ℕ) : ℚ :=
  (m.factorial : ℚ) *
    PowerSeries.coeff m
      (∑ n ∈ Finset.range (m + 1),
        ∏ k ∈ Finset.range n, (PowerSeries.exp ℚ ^ (2 * k + 1) - 1))

noncomputable def a215066Int (m : ℕ) : ℤ :=
  (a215066 m).num

noncomputable def balaA215066Egf1 (K : ℕ) : PowerSeries ℚ :=
  ∑ n ∈ Finset.range (K + 1),
    (-1 : PowerSeries ℚ) ^ n *
      ∏ k ∈ Finset.range n,
        (1 + (-1 : PowerSeries ℚ) ^ (k + 1) *
          PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) ^ (k + 1))

noncomputable def balaA215066Egf2 (K : ℕ) : PowerSeries ℚ :=
  ∑ n ∈ Finset.range (K + 1),
    (-1 : PowerSeries ℚ) ^ n * PowerSeries.exp ℚ ^ (n + 1) *
      ∏ k ∈ Finset.range n,
        (1 + (-1 : PowerSeries ℚ) ^ (k + 1) * PowerSeries.exp ℚ ^ (k + 1)) ^ 2

noncomputable def balaA215066Egf3 (K : ℕ) : PowerSeries ℚ :=
  PowerSeries.C (1 / 2 : ℚ) *
    (1 + ∑ n ∈ Finset.range (K + 1),
      PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) ^ (n + 1) *
        ∏ k ∈ Finset.range n,
          (1 + (-1 : PowerSeries ℚ) ^ (k + 1) *
            PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) ^ (k + 1)))

def psi24 (r : ℕ) : ℤ :=
  let m := r % 24
  if m = 1 ∨ m = 5 ∨ m = 7 ∨ m = 11 then 1
  else if m = 13 ∨ m = 17 ∨ m = 19 ∨ m = 23 then -1
  else 0

noncomputable def formalCos : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if n % 2 = 0 then (-1 : ℚ) ^ (n / 2) / (n.factorial : ℚ) else 0

noncomputable def eulerMod24 (j : ℕ) : ℚ :=
  ((2 * j).factorial : ℚ) *
    PowerSeries.coeff (2 * j)
      ((PowerSeries.rescale (5 : ℚ) formalCos + formalCos) *
        (PowerSeries.rescale (6 : ℚ) formalCos)⁻¹)

def stirlingSecond : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stirlingSecond n (k + 1) + stirlingSecond n k

def signedStirlingFirst : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => signedStirlingFirst n k - (n : ℤ) * signedStirlingFirst n (k + 1)

def maxPrimeExponent (k : ℕ) : ℕ :=
  k.primeFactors.sup fun p => k.factorization p

theorem odd_habiro_identity {R : Type*} [CommRing R] (q : Rˣ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), oddHabiroTerm q n) -
        (∑ n ∈ Finset.range (2 * N + 2), altInvHabiroTerm q n) =
      oddHabiroRemainder q N := by
  sorry

theorem weighted_inv_habiro_telescoping {R : Type*} [CommRing R] (q : Rˣ) (N : ℕ) :
    1 + (∑ n ∈ Finset.range (N + 1), weightedInvHabiroTerm q n) =
      2 * (∑ n ∈ Finset.range (N + 1), altInvHabiroTerm q n) + altInvHabiroTerm q (N + 1) := by
  sorry

theorem mock_theta_phi_telescoping {R : Type*} [CommRing R] (q : Rˣ) (N : ℕ) :
    1 + (∑ n ∈ Finset.range (N + 1), mockThetaPhiTerm q n) =
      2 * (∑ n ∈ Finset.range (N + 1), oddHabiroTerm q n) + oddHabiroTerm q (N + 1) := by
  sorry

theorem unimodal_habiro_duality {R : Type*} [CommRing R] (x p : Rˣ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), unimodalDualLeft x p n) +
        (∑ n ∈ Finset.range (N + 1), unimodalRankTerm x p n) =
      unimodalHabiroRemainder x p N := by
  sorry

theorem bopr_rank_parity_finite_duality {R : Type*} [CommRing R] (p : Rˣ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1),
        (p : R) ^ (n + 1) * ∏ k ∈ Finset.range n, (1 - (p : R) ^ (k + 1)) ^ 2) -
      (∑ n ∈ Finset.range (N + 1),
        ∏ k ∈ Finset.range n, (1 - ((p⁻¹ : Rˣ) : R) ^ (k + 1))) =
      unimodalHabiroRemainder (-1 : Rˣ) p N := by
  sorry

theorem bala_g1_eq_g2_finite {R : Type*} [CommRing R] (q : Rˣ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), altInvHabiroTerm q n) -
        (∑ n ∈ Finset.range (N + 1), squaredHabiroTerm q n) =
      unimodalHabiroRemainder (1 : Rˣ) (-q) N := by
  sorry

theorem five_series_eq_at_odd_root_of_unity {R : Type*} [CommRing R] (q : Rˣ) {M N : ℕ}
    (hq : (q : R) ^ (2 * M + 1) = 1) (hMN : M ≤ N) :
    let g0 := ∑ n ∈ Finset.range (N + 1), oddHabiroTerm q n
    (∑ n ∈ Finset.range (2 * N + 2), altInvHabiroTerm q n) = g0 ∧
      (∑ n ∈ Finset.range (2 * N + 2), squaredHabiroTerm q n) = g0 ∧
      1 + (∑ n ∈ Finset.range (2 * N + 2), weightedInvHabiroTerm q n) = 2 * g0 ∧
      1 + (∑ n ∈ Finset.range (N + 1), mockThetaPhiTerm q n) = 2 * g0 := by
  sorry

theorem three_series_eq_at_doubly_even_root_of_unity {R : Type*} [CommRing R] (q : Rˣ) {M N : ℕ}
    (hM : 1 ≤ M) (hq : (q : R) ^ (2 * M) = -1) (hMN : 2 * M - 1 ≤ N) :
    let g1 := ∑ n ∈ Finset.range (N + 1), altInvHabiroTerm q n
    (∑ n ∈ Finset.range (N + 1), squaredHabiroTerm q n) = g1 ∧
      1 + (∑ n ∈ Finset.range (N + 1), weightedInvHabiroTerm q n) = 2 * g1 := by
  sorry

theorem bala_conjectures_formal_int (q : (PowerSeries ℤ)ˣ)
    (hq : (q : PowerSeries ℤ) = 1 + PowerSeries.X) :
    (∀ m K : ℕ, 2 * m ≤ K →
      PowerSeries.coeff m (∑ n ∈ Finset.range (K + 1), altInvHabiroTerm q n) = a207569Int m) ∧
    (∀ m K : ℕ, m ≤ K →
      PowerSeries.coeff m (∑ n ∈ Finset.range (K + 1), squaredHabiroTerm q n) = a207569Int m) ∧
    (∀ m K : ℕ, 2 * m ≤ K →
      PowerSeries.coeff m (1 + ∑ n ∈ Finset.range (K + 1), weightedInvHabiroTerm q n) =
        2 * a207569Int m) ∧
    (∀ m K : ℕ, m ≤ K →
      PowerSeries.coeff m (1 + ∑ n ∈ Finset.range (K + 1), mockThetaPhiTerm q n) =
        2 * a207569Int m) := by
  sorry

theorem bala_a207569_conjectures :
    (∀ m : ℕ, a207569 m = (a207569Int m : ℚ)) ∧
    (∀ m K : ℕ, 2 * m ≤ K → PowerSeries.coeff m (balaGf1 K) = a207569 m) ∧
    (∀ m K : ℕ, m ≤ K → PowerSeries.coeff m (balaGf2 K) = a207569 m) ∧
    (∀ m K : ℕ, 2 * m ≤ K → PowerSeries.coeff m (balaGf3 K) = a207569 m) ∧
    (∀ m K : ℕ, m ≤ K → PowerSeries.coeff m (balaGf4 K) = a207569 m) := by
  sorry

theorem bala_a215066_egf_conjecture :
    (∀ m K : ℕ, 2 * m ≤ K →
      (m.factorial : ℚ) * PowerSeries.coeff m (balaA215066Egf1 K) = a215066 m) ∧
    (∀ m K : ℕ, m ≤ K →
      (m.factorial : ℚ) * PowerSeries.coeff m (balaA215066Egf2 K) = a215066 m) ∧
    (∀ m K : ℕ, 2 * m ≤ K →
      (m.factorial : ℚ) * PowerSeries.coeff m (balaA215066Egf3 K) = a215066 m) := by
  sorry

theorem rogers_mod24_false_theta {u : ℝ} (hu : |u| < 1) :
    (1 + ∑' n : ℕ, u ^ (n + 1) * ∏ k ∈ Finset.range n, (1 + (-u) ^ (k + 1))) =
        (∑' k : ℕ, (-1 : ℝ) ^ (k / 2) * u ^ (k * (3 * k + 1) / 2) * (1 + u ^ (2 * k + 1))) ∧
      (∑' k : ℕ, (-1 : ℝ) ^ (k / 2) * u ^ (k * (3 * k + 1) / 2) * (1 + u ^ (2 * k + 1))) =
        (∑' r : ℕ, (psi24 r : ℝ) * u ^ ((r ^ 2 - 1) / 24)) := by
  sorry

theorem a207569_stirling_bridge (m : ℕ) :
    a215066 m =
        (∑ d ∈ Finset.range (m + 1),
          a207569 d * (d.factorial : ℚ) * (stirlingSecond m d : ℚ)) ∧
      (m.factorial : ℚ) * a207569 m =
        ∑ j ∈ Finset.range (m + 1), (signedStirlingFirst m j : ℚ) * a215066 j := by
  sorry

theorem a215066_shifted_gauss_and_totient :
    (∀ m : ℕ, a215066 m = (a215066Int m : ℚ)) ∧
    (∀ p : ℕ, Nat.Prime p → ∀ i n r : ℕ, 1 ≤ n → 1 ≤ r →
      (p : ℤ) ^ r ∣ a215066Int (i + n * p ^ r) - a215066Int (i + n * p ^ (r - 1))) ∧
    (∀ k m : ℕ, 1 ≤ k → maxPrimeExponent k ≤ m →
      (k : ℤ) ∣ a215066Int (m + Nat.totient k) - a215066Int m) := by
  sorry

theorem eulerMod24_recurrence :
    eulerMod24 0 = 2 ∧
      ∀ j : ℕ,
        eulerMod24 (j + 1) =
          (-1 : ℚ) ^ (j + 1) * ((5 : ℚ) ^ (2 * (j + 1)) + 1) -
            ∑ l ∈ Finset.range (j + 1),
              (-1 : ℚ) ^ (j + 1 - l) * (Nat.choose (2 * (j + 1)) (2 * l) : ℚ) *
                (36 : ℚ) ^ (j + 1 - l) * eulerMod24 l := by
  sorry

theorem a207569_and_a215066_initial_values :
    (a207569 0 = 1 ∧ a207569 1 = 1 ∧ a207569 2 = 3 ∧
      a207569 3 = 18 ∧ a207569 4 = 151 ∧ a207569 5 = 1640) ∧
    (a215066 0 = 1 ∧ a215066 1 = 1 ∧ a215066 2 = 7 ∧
      a215066 3 = 127 ∧ a215066 4 = 4315 ∧ a215066 5 = 235831) ∧
    (eulerMod24 0 = 2 ∧ eulerMod24 1 = 46 ∧ eulerMod24 2 = 7970 ∧ eulerMod24 3 = 3487246) := by
  sorry

end OeisA207569

end
