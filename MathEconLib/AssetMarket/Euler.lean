/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.AssetMarket.Consumption
public import MathEconLib.AssetMarket.DiscountFactor
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Euler restrictions from portfolio choice

For time-additive expected utility, a feasible increase in a position gives a
one-sided pricing bound. A two-sided perturbation gives equality. If every
portfolio direction is free and current marginal utility is nonzero, marginal
rates of substitution price all traded payoffs.

The marginal utilities are derivatives at the consumption plan chosen by the
household. Concavity is unnecessary for the first-order restrictions.

## Reference

John H. Cochrane (2005), [Asset Pricing](https://www.johnhcochrane.com/asset-pricing),
revised edition, chapter 1.
-/

@[expose] public section

open Filter Topology MathEconLib.Preferences MathEconLib.Probability

namespace MathEconLib.AssetMarket

variable {Ω : Type*} [Fintype Ω]

/-- Time-additive expected utility, allowing state-dependent continuation utility. -/
noncomputable def datedUtility (p : FinDist Ω) (β : ℝ) (u : ℝ → ℝ) (v : Ω → ℝ → ℝ)
    (c : ℝ × (Ω → ℝ)) : ℝ :=
  u c.1 + β * p.expect (fun ω ↦ v ω (c.2 ω))

namespace Market

variable {A : Type*} [Fintype A] {M : Market A Ω} {e : ℝ × (Ω → ℝ)} {S : Set (A → ℝ)}
  {θ : A → ℝ} {p : FinDist Ω} {β : ℝ} {u : ℝ → ℝ} {v : Ω → ℝ → ℝ} {a : ℝ} {b : Ω → ℝ}

/-- The marginal benefit of a direction, less its cost in current utility units. -/
theorem hasDerivAt_datedUtility (p : FinDist Ω) (β : ℝ)
    (hu : HasDerivAt u a (M.consumption e θ).1)
    (hv : ∀ ω, HasDerivAt (v ω) (b ω) ((M.consumption e θ).2 ω)) (d : A → ℝ) :
    HasDerivAt (fun t : ℝ ↦ datedUtility p β u v (M.consumption e (θ + t • d)))
      (β * p.expect (fun ω ↦ b ω * M.delivery d ω) - a * M.cost d) 0 := by
  have h₀ := hu.comp_of_eq (0 : ℝ)
    ((hasDerivAt_mul_const (M.cost d)).const_sub (M.consumption e θ).1) (by simp)
  have h₁ : HasDerivAt
      (fun t : ℝ ↦ p.expect (fun ω ↦ v ω ((M.consumption e θ).2 ω + t * M.delivery d ω)))
      (p.expect (fun ω ↦ b ω * M.delivery d ω)) 0 := by
    simp only [FinDist.expect_eq_sum, smul_eq_mul]
    refine HasDerivAt.fun_sum fun ω _ ↦ ?_
    exact ((hv ω).comp_of_eq (0 : ℝ)
      ((hasDerivAt_mul_const (M.delivery d ω)).const_add ((M.consumption e θ).2 ω))
      (by simp)).const_mul (p.pmf ω)
  rw [sub_eq_neg_add, ← mul_neg]
  simpa only [datedUtility, consumption_add_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Function.comp_def] using! h₀.add (h₁.const_mul β)

/-- A direction available for small purchases has marginal value at most its cost. -/
theorem euler_le_of_mem_portfolioDemand
    (h : θ ∈ M.portfolioDemand e S (Preference.ofUtility (datedUtility p β u v)))
    (hu : HasDerivAt u a (M.consumption e θ).1)
    (hv : ∀ ω, HasDerivAt (v ω) (b ω) ((M.consumption e θ).2 ω)) (d : A → ℝ)
    (hd : ∀ᶠ t : ℝ in 𝓝[>] 0, θ + t • d ∈ S) :
    β * p.expect (fun ω ↦ b ω * M.delivery d ω) ≤ a * M.cost d := by
  rw [← sub_nonpos]
  apply le_of_tendsto (hasDerivAt_datedUtility p β hu hv d).tendsto_slope_zero_right
  filter_upwards [hd, (M.eventually_mem_feasiblePortfolios e S h.1 d).filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hf htpos
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt htpos))
    (sub_nonpos.mpr (h.2 (hf ht)))

/-- The consumption Euler equation along every free portfolio direction. -/
theorem euler_eq_of_mem_portfolioDemand
    (h : θ ∈ M.portfolioDemand e S (Preference.ofUtility (datedUtility p β u v)))
    (hu : HasDerivAt u a (M.consumption e θ).1)
    (hv : ∀ ω, HasDerivAt (v ω) (b ω) ((M.consumption e θ).2 ω)) (d : A → ℝ)
    (hd : ∀ᶠ t : ℝ in 𝓝 0, θ + t • d ∈ S) :
    β * p.expect (fun ω ↦ b ω * M.delivery d ω) = a * M.cost d := by
  have hmax : IsLocalMax
      (fun t : ℝ ↦ datedUtility p β u v (M.consumption e (θ + t • d))) 0 := by
    filter_upwards [hd, M.eventually_mem_feasiblePortfolios e S h.1 d] with t ht hf
    rw [zero_smul, add_zero]
    exact h.2 (hf ht)
  exact sub_eq_zero.mp (hmax.hasDerivAt_eq_zero (hasDerivAt_datedUtility p β hu hv d))

/-- The Euler equations in all directions are equivalent to the SDF identity
when date-zero marginal utility is nonzero. -/
theorem isSDF_marginal_iff (M : Market A Ω) (p : FinDist Ω) (β : ℝ) (ha : a ≠ 0)
    (b : Ω → ℝ) :
    M.IsSDF p (fun ω ↦ β * b ω / a) ↔
      ∀ d, β * p.expect (fun ω ↦ b ω * M.delivery d ω) = a * M.cost d := by
  have h (d : A → ℝ) : a * p.expect (fun ω ↦ β * b ω / a * M.delivery d ω) =
      β * p.expect (fun ω ↦ b ω * M.delivery d ω) := by
    simp only [FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    field_simp
  unfold IsSDF
  apply forall_congr'
  intro d
  rw [← h d, mul_right_inj' ha, eq_comm]

/-- If all directions can be traded locally, the ratio of discounted marginal
utilities prices every portfolio, including large trades outside the feasible set. -/
theorem isSDF_of_mem_portfolioDemand
    (h : θ ∈ M.portfolioDemand e S (Preference.ofUtility (datedUtility p β u v)))
    (hu : HasDerivAt u a (M.consumption e θ).1)
    (hv : ∀ ω, HasDerivAt (v ω) (b ω) ((M.consumption e θ).2 ω)) (ha : a ≠ 0)
    (hS : ∀ d, ∀ᶠ t : ℝ in 𝓝 0, θ + t • d ∈ S) :
    M.IsSDF p (fun ω ↦ β * b ω / a) :=
  (M.isSDF_marginal_iff p β ha b).mpr fun d ↦ euler_eq_of_mem_portfolioDemand h hu hv d (hS d)

end Market

end MathEconLib.AssetMarket
