/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.AssetMarket.Pricing
public import MathEconLib.GeneralEquilibrium.PureExchange.Basic

import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Dated consumption and pure exchange

Commodity zero is consumption today. Commodity `i.succ` is consumption in future
state `i`. State prices `q` therefore induce the dated vector `Fin.cons 1 q`.

An exact portfolio implementation uses the budget hyperplane. Allowing a household
to leave some date-zero resources unspent recovers the weak budget inequality.
Completeness then yields the usual pure-exchange demand problem. A single linear
selection of replicating portfolios preserves market clearing even with redundant
assets. At a clearing allocation, each household's budget binds by summation.

## Reference

Stephen F. LeRoy and Jan Werner (2014),
[Principles of Financial Economics](https://www.cambridge.org/core/books/principles-of-financial-economics/A69A74BDDD43DC8F4ABD031F7A3848D2),
2nd ed., equilibrium with complete markets.
-/

@[expose] public section

open MathEconLib.Preferences MathEconLib.RevealedPreference
open MathEconLib.GeneralEquilibrium.PureExchange

namespace MathEconLib.AssetMarket.Market

variable {A Ω I : Type*} [Fintype A] (M : Market A Ω)

/-- A linear selection of replicating portfolios sends zero aggregate net delivery to
zero aggregate holdings. Replicating portfolios need not be unique. -/
theorem exists_clearing_portfolios [Fintype I] (hc : M.IsComplete) (z : I → Ω → ℝ)
    (hz : ∑ i, z i = 0) :
    ∃ θ : I → A → ℝ, ∑ i, θ i = 0 ∧ ∀ i, M.delivery (θ i) = z i := by
  obtain ⟨L, hL⟩ := M.delivery.exists_rightInverse_of_surjective hc
  refine ⟨fun i ↦ L (z i), ?_, fun i ↦ ?_⟩
  · rw [← map_sum, hz, map_zero]
  · exact LinearMap.congr_fun hL (z i)

section Dated

variable [Fintype Ω] {q : Ω → ℝ}

/-- Implementability without disposal requires a marketed future payoff and exact
exhaustion of the dated budget. -/
theorem exists_portfolio_iff (hq : M.IsStatePrice q) (z₀ : ℝ) (z : Ω → ℝ) :
    (∃ θ, z₀ + M.cost θ = 0 ∧ M.delivery θ = z) ↔
      z ∈ M.marketed ∧ z₀ + q ⬝ᵥ z = 0 := by
  constructor
  · rintro ⟨θ, h, rfl⟩
    exact ⟨⟨θ, rfl⟩, by rw [← hq θ, h]⟩
  · rintro ⟨⟨θ, rfl⟩, h⟩
    exact ⟨θ, by rw [hq θ, h], rfl⟩

/-- Allow unused wealth at date zero, retaining exact future delivery. -/
theorem exists_portfolio_with_disposal_iff (hq : M.IsStatePrice q) (z₀ : ℝ) (z : Ω → ℝ) :
    (∃ θ, z₀ + M.cost θ ≤ 0 ∧ M.delivery θ = z) ↔
      z ∈ M.marketed ∧ z₀ + q ⬝ᵥ z ≤ 0 := by
  constructor
  · rintro ⟨θ, h, rfl⟩
    exact ⟨⟨θ, rfl⟩, by rwa [← hq θ]⟩
  · rintro ⟨⟨θ, rfl⟩, h⟩
    exact ⟨θ, by rwa [hq θ], rfl⟩

end Dated

variable {L : ℕ} (N : Market A (Fin L)) {q : Bundle L}

private theorem budget_iff (q e : Bundle L) (x : Orthant L) :
    x ∈ budgetSet e q ↔ dot q (x.val - e) ≤ 0 := by
  rw [dot_sub, sub_nonpos]
  rfl

/-- Write the dated budget as the cost of today's net consumption plus the price
of tomorrow's state-contingent net consumption. -/
theorem mem_budgetSet_cons_iff (q : Bundle L) (e : Bundle (L + 1)) (x : Orthant (L + 1)) :
    x ∈ budgetSet e (Fin.cons 1 q) ↔
      x.val 0 - e 0 + q ⬝ᵥ (fun i ↦ x.val i.succ - e i.succ) ≤ 0 := by
  rw [budget_iff, dot, dotProduct, Fin.sum_univ_succ]
  simp [dotProduct]

/-- Under completeness, the pure-exchange budget is exactly the consumption
obtainable by trading and leaving any surplus at date zero unspent. -/
theorem mem_budgetSet_iff_exists_portfolio (hc : N.IsComplete) (hq : N.IsStatePrice q)
    (e : Bundle (L + 1)) (x : Orthant (L + 1)) :
    x ∈ budgetSet e (Fin.cons 1 q) ↔
      ∃ θ, x.val 0 - e 0 + N.cost θ ≤ 0 ∧
        N.delivery θ = (fun i ↦ x.val i.succ - e i.succ) := by
  rw [mem_budgetSet_cons_iff, N.exists_portfolio_with_disposal_iff hq,
    N.mem_marketed_iff, and_iff_right (N.isComplete_iff_surjective.mp hc _)]

/-- Pure-exchange demand can be tested by comparing against portfolios and feasible
choices of date-zero consumption. -/
theorem mem_demand_iff_portfolios (hc : N.IsComplete) (hq : N.IsStatePrice q)
    (P : CompletePreference (Orthant (L + 1))) (e : Bundle (L + 1)) (x : Orthant (L + 1)) :
    x ∈ demand P e (Fin.cons 1 q) ↔
      (∃ θ, x.val 0 - e 0 + N.cost θ ≤ 0 ∧
        N.delivery θ = (fun i ↦ x.val i.succ - e i.succ)) ∧
      ∀ (y : Orthant (L + 1)) θ, y.val 0 - e 0 + N.cost θ ≤ 0 →
        N.delivery θ = (fun i ↦ y.val i.succ - e i.succ) → P.le y x := by
  simp only [mem_demand, N.mem_budgetSet_iff_exists_portfolio hc hq, forall_exists_index,
    and_imp]

variable [Fintype I]

/-- A clearing allocation affordable at the dated price vector admits clearing
portfolios with no disposal. Summing individual budget inequalities forces equality
for each household, without monotonicity assumptions on preferences. -/
theorem exists_exact_portfolios_of_clearing (hc : N.IsComplete) (hq : N.IsStatePrice q)
    {e : I → Bundle (L + 1)} {x : I → Orthant (L + 1)}
    (hb : ∀ i, x i ∈ budgetSet (e i) (Fin.cons 1 q))
    (hclear : (∑ i, (x i).val) = ∑ i, e i) :
    ∃ θ : I → A → ℝ, ∑ i, θ i = 0 ∧ ∀ i,
      (x i).val 0 - e i 0 + N.cost (θ i) = 0 ∧
      N.delivery (θ i) = (fun s ↦ (x i).val s.succ - e i s.succ) := by
  let z (i : I) := fun s : Fin L ↦ (x i).val s.succ - e i s.succ
  have hs (j) : ∑ i, (x i).val j = ∑ i, e i j := by
    simpa only [Finset.sum_apply] using congrFun hclear j
  have hz : ∑ i, z i = 0 := by
    ext s
    simp only [z, Finset.sum_apply, Finset.sum_sub_distrib, hs, sub_self, Pi.zero_apply]
  obtain ⟨θ, hθ, hD⟩ := N.exists_clearing_portfolios hc z hz
  let b := fun i ↦ (x i).val 0 - e i 0 + N.cost (θ i)
  have hn (i) : b i ≤ 0 := by
    unfold b
    rw [hq (θ i), hD i]
    exact (mem_budgetSet_cons_iff q _ _).mp (hb i)
  have hsum : ∑ i, b i = 0 := by
    unfold b
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hs, ← map_sum, hθ, map_zero,
      sub_self, add_zero]
  exact ⟨θ, hθ, fun i ↦
    ⟨(Finset.sum_eq_zero_iff_of_nonpos (fun i _ ↦ hn i)).mp hsum i (Finset.mem_univ _), hD i⟩⟩

/-- **Implementation of a Walrasian equilibrium by securities.** For complete delivery,
the existing pure-exchange predicate is equivalent to exact implementation by portfolios
in zero net supply together with household optimality against all affordable deviations.
Only deviations may leave slack at date zero. -/
theorem isWalrasianEquilibrium_iff_portfolios (hc : N.IsComplete) (hq : N.IsStatePrice q)
    (hp : 0 ≤ q) {e : I → Bundle (L + 1)} (he : ∀ i, Nonnegative (e i))
    (P : I → CompletePreference (Orthant (L + 1))) (x : I → Orthant (L + 1)) :
    IsWalrasianEquilibrium e P (Fin.cons 1 q) x ↔
      (∃ θ : I → A → ℝ, ∑ i, θ i = 0 ∧ ∀ i,
        (x i).val 0 - e i 0 + N.cost (θ i) = 0 ∧
        N.delivery (θ i) = (fun s ↦ (x i).val s.succ - e i s.succ)) ∧
      ∀ i (y : Orthant (L + 1)) η, y.val 0 - e i 0 + N.cost η ≤ 0 →
        N.delivery η = (fun s ↦ y.val s.succ - e i s.succ) → (P i).le y (x i) := by
  constructor
  · intro h
    exact ⟨N.exists_exact_portfolios_of_clearing hc hq h.budget_feasible h.clearing,
      fun i y η hη hD ↦ h.optimal i y
        ((N.mem_budgetSet_iff_exists_portfolio hc hq _ _).mpr ⟨η, hη, hD⟩)⟩
  · rintro ⟨⟨θ, hθ, h⟩, ho⟩
    refine ⟨he, ?_, ?_, fun i ↦ ?_, fun i y hy ↦ ?_, ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => simp
      | succ j => simpa using hp j
    · intro hzero
      have := congrFun hzero 0
      simp at this
    · exact (N.mem_budgetSet_iff_exists_portfolio hc hq _ _).mpr
        ⟨θ i, (h i).1.le, (h i).2⟩
    · obtain ⟨η, hη, hD⟩ := (N.mem_budgetSet_iff_exists_portfolio hc hq _ _).mp hy
      exact ho i y η hη hD
    · ext j
      simp only [Finset.sum_apply]
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      cases j using Fin.cases with
      | zero =>
        have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset I) = Finset.univ)
          (fun i _ ↦ (h i).1)
        rw [Finset.sum_const_zero, Finset.sum_add_distrib, ← map_sum, hθ, map_zero, add_zero]
          at hsum
        exact hsum
      | succ s =>
        have hh : ∑ i, N.delivery (θ i) = 0 := by rw [← map_sum, hθ, map_zero]
        simpa only [Finset.sum_apply, fun i ↦ (h i).2, Pi.zero_apply] using congrFun hh s

end MathEconLib.AssetMarket.Market
