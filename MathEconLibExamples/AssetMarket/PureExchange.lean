/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.AssetMarket.PureExchange
public import MathEconLibExamples.GeneralEquilibrium.PureExchange.Linear

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Redundant bonds and a slack budget

Use the two households and tied demands of the linear pure-exchange example.
Good zero is consumption today and good one is consumption in a single future state.
A bond trades alongside an identical copy. A household can choose either copy, and
market clearing requires consistent choices across households.

A separate affordable bundle preserves tomorrow's endowment and discards one unit
today. It has no exact portfolio implementation.
-/

@[expose] public section

open MathEconLib.AssetMarket MathEconLib.RevealedPreference
open MathEconLib.GeneralEquilibrium.PureExchange
open MathEconLib.GeneralEquilibrium.PureExchange.Examples.Linear

namespace MathEconLib.Examples.DatedExchange

/-- Two copies of a riskless bond with unit price and unit payoff. -/
noncomputable def market : Market (Fin 2) (Fin 1) where
  price := 1
  payoff := Matrix.of fun _ _ ↦ 1

theorem price : market.IsStatePrice 1 := by
  rw [Market.isStatePrice_iff_forall_asset]
  intro a
  simp [market, dotProduct, Matrix.col]

theorem complete : market.IsComplete := by
  apply market.isComplete_iff_surjective.mpr
  intro y
  refine ⟨![y 0, 0], ?_⟩
  ext j
  fin_cases j
  simp [market, Market.delivery_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The two households choose opposite corners of their common budget. -/
def allocation : Fin 2 → Orthant 2 := ![leftChoice, rightChoice]

theorem equilibrium :
    IsWalrasianEquilibrium endowment (fun _ ↦ sumPreference)
      (Fin.cons 1 (1 : Bundle 1)) allocation := by
  have hp : (Fin.cons 1 (1 : Bundle 1) : Bundle 2) = 1 := by
    ext j
    fin_cases j <;> rfl
  rw [hp]
  have hv (i) : dot 1 (allocation i).val = dot 1 (endowment i) := by
    fin_cases i <;>
      norm_num [allocation, endowment, dot, dotProduct, leftChoice, rightChoice, Fin.sum_univ_two]
  refine ⟨fun i j ↦ (endowment_pos i j).le, fun _ ↦ zero_le_one, one_ne_zero,
    fun i ↦ (hv i).le, fun i y hy ↦ ?_, ?_⟩
  · rw [sumPreference_le, hv]
    exact hy
  · ext j
    fin_cases j <;> norm_num [allocation, leftChoice, rightChoice, endowment, Fin.sum_univ_two]

/-- The general implementation theorem supplies clearing positions and optimality
against all portfolio deviations, including those with slack. -/
theorem implemented :
    (∃ θ : Fin 2 → Fin 2 → ℝ, ∑ i, θ i = 0 ∧ ∀ i,
      (allocation i).val 0 - endowment i 0 + market.cost (θ i) = 0 ∧
      market.delivery (θ i) = (fun s ↦ (allocation i).val s.succ - endowment i s.succ)) ∧
    ∀ i (y : Orthant 2) η, y.val 0 - endowment i 0 + market.cost η ≤ 0 →
      market.delivery η = (fun s ↦ y.val s.succ - endowment i s.succ) →
      sumPreference.le y (allocation i) :=
  (market.isWalrasianEquilibrium_iff_portfolios complete price
    (fun _ ↦ zero_le_one) (fun i j ↦ (endowment_pos i j).le)
    (fun _ ↦ sumPreference) allocation).mp equilibrium

/-- Every real number gives different portfolios clearing the same allocation. -/
theorem many_implementations :
    ∃ f : ℝ → Fin 2 → Fin 2 → ℝ, Function.Injective f ∧
      ∀ r, ∑ i, f r i = 0 ∧ ∀ i,
        (allocation i).val 0 - endowment i 0 + market.cost (f r i) = 0 ∧
        market.delivery (f r i) = (fun s ↦ (allocation i).val s.succ - endowment i s.succ) := by
  let v (r : ℝ) := ![r, -1 - r]
  refine ⟨fun r ↦ ![v r, -v r], ?_, fun r ↦ ⟨?_, ?_⟩⟩
  · intro r s h
    exact congrFun (congrFun h 0) 0
  · simp [Fin.sum_univ_two]
  · intro i
    constructor
    · fin_cases i <;> norm_num [market, Market.cost_apply, allocation, endowment, v,
        leftChoice, rightChoice, dotProduct, Fin.sum_univ_two]
    · ext j
      fin_cases i <;> fin_cases j <;> norm_num [market, Market.delivery_apply, allocation,
        endowment, v, leftChoice, rightChoice, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Consume the future endowment and leave the entire current endowment unspent. -/
def slack : Orthant 2 := ⟨![0, 1], by intro j; fin_cases j <;> norm_num⟩

theorem slack_budget :
    slack ∈ budgetSet 1 (Fin.cons 1 (1 : Bundle 1)) ∧
    ¬∃ θ, slack.val 0 - 1 + market.cost θ = 0 ∧
      market.delivery θ = (fun s ↦ slack.val s.succ - 1) := by
  constructor
  · apply (market.mem_budgetSet_iff_exists_portfolio complete price _ _).mpr
    refine ⟨0, ?_, ?_⟩
    · norm_num [slack]
    · ext s
      fin_cases s
      norm_num [slack]
  · rw [market.exists_portfolio_iff price]
    exact fun h ↦ by
      have he := h.2
      norm_num [slack, dotProduct, Fin.sum_univ_succ] at he

end MathEconLib.Examples.DatedExchange
