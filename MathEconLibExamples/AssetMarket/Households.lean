/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.AssetMarket.LogViability
public import MathEconLibExamples.AssetMarket.TwoState
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A security changes the equilibrium price of the bond

Two households share log preferences and a uniform belief, but receive opposite
endowments tomorrow. With only the bond they choose zero trade and disagree about
the first state claim. They price the bond at `3/4`. Pricing from aggregate
endowments would instead give `2/3`.

When the state claim is introduced, the market clears at bond price `2/3` with
equal consumption across households and states. Both sets of prices are supported
by individual optimality over all feasible deviations. A separate household facing
a ban on short sales illustrates a strict Euler inequality.
-/

@[expose] public section

open Set MathEconLib.AssetMarket MathEconLib.Probability

namespace MathEconLib.Examples.TwoState

/-- Both households have one unit today. Their future endowments sum to three
in each state. -/
noncomputable def endowment (i : Fin 2) : ℝ × (Fin 2 → ℝ) :=
  (1, if i = 0 then ![2, 1] else ![1, 2])

/-- Both households can optimize while leaving the bond in zero net supply. -/
theorem noTrade :
    (∑ _i : Fin 2, (0 : Unit → ℝ)) = 0 ∧
    ∀ i, 0 ∈ bondOnly.portfolioDemand (endowment i) univ (logPreference FinDist.uniform 1) := by
  refine ⟨by simp, fun i ↦ ?_⟩
  rw [Market.zero_mem_portfolioDemand_log_iff _ _ zero_le_one]
  refine ⟨zero_lt_one, fun ω ↦ ?_, fun θ ↦ ?_⟩
  · fin_cases i <;> fin_cases ω <;> norm_num [endowment]
  · simp only [bondOnly_delivery]
    fin_cases i <;> norm_num [Market.cost_apply, bondOnly, dotProduct, logFactor, endowment,
      FinDist.expect_eq_sum, smul_eq_mul, FinDist.uniform_pmf, Fin.sum_univ_two] <;> ring

/-- Both agree on the bond while their marginal prices for the first state
claim differ by one quarter. -/
theorem noTrade_values :
    (∀ i, FinDist.uniform.expect (logFactor 1 (endowment i)) = bondOnly.price ()) ∧
    FinDist.uniform.expect (fun ω ↦ logFactor 1 (endowment 0) ω * (![1, 0] : Fin 2 → ℝ) ω)
      = 1 / 4 ∧
    FinDist.uniform.expect (fun ω ↦ logFactor 1 (endowment 1) ω * (![1, 0] : Fin 2 → ℝ) ω)
      = 1 / 2 := by
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · have hs := ((bondOnly.zero_mem_portfolioDemand_log_iff FinDist.uniform zero_le_one
      (endowment i)).mp (noTrade.2 i)).2.2
    have hd : bondOnly.delivery (Pi.single () 1) = 1 := by
      ext ω
      simp [bondOnly_delivery]
    rw [← hs.cost_eq_expect_of_delivery_one FinDist.uniform hd, Market.cost_single_one]
  all_goals norm_num [logFactor, endowment, FinDist.expect_eq_sum, smul_eq_mul,
    FinDist.uniform_pmf, Fin.sum_univ_two]

/-- The bond plus the first state claim, now priced to clear both markets. -/
noncomputable def withUnit : Market (Fin 2) (Fin 2) :=
  {market with price := ![2 / 3, 1 / 3]}

/-- Buy the bond and sell the state claim, or take the opposite side. -/
noncomputable def position (i : Fin 2) : Fin 2 → ℝ :=
  if i = 0 then ![1 / 2, -1] else ![-1 / 2, 1]

theorem consumption_withUnit (i : Fin 2) :
    withUnit.consumption (endowment i) (position i) = (1, fun _ ↦ 3 / 2) := by
  ext ω
  · fin_cases i <;> norm_num [Market.consumption, Market.cost_apply, dotProduct, endowment,
      withUnit, position, Fin.sum_univ_two]
  · change (endowment i).2 ω + withUnit.delivery (position i) ω = 3 / 2
    rw [Market.delivery_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i <;> fin_cases ω <;> norm_num [endowment, withUnit, position, market]

/-- Trade shares the risk. The new positions clear, and each is optimal among
all portfolios leaving strictly positive consumption. -/
theorem trade :
    ∑ i, position i = 0 ∧ ∀ i, position i ∈ withUnit.portfolioDemand (endowment i) univ
      (logPreference FinDist.uniform 1) := by
  constructor
  · ext a
    fin_cases a <;> norm_num [Fin.sum_univ_two, position]
  · intro i
    have hf : position i ∈ withUnit.feasiblePortfolios (endowment i) univ := by
      refine ⟨mem_univ _, ?_⟩
      rw [consumption_withUnit]
      norm_num
    rw [Market.mem_portfolioDemand_log_iff _ _ zero_le_one hf, consumption_withUnit]
    intro θ
    norm_num [Market.cost_apply, Market.delivery_apply, withUnit, market, logFactor,
      dotProduct, Matrix.mulVec, Fin.sum_univ_two, FinDist.expect_eq_sum, smul_eq_mul,
      FinDist.uniform_pmf]
    ring

/-- The original bond payoff is unchanged. The aggregate valuation misses the
incomplete-market price and agrees with the complete-market one. -/
theorem bond_price_falls :
    (∀ ω, bondOnly.payoff ω () = withUnit.payoff ω 0) ∧
    FinDist.uniform.expect (logFactor 1 (∑ i, endowment i)) = withUnit.price 0 ∧
    withUnit.price 0 < bondOnly.price () := by
  refine ⟨fun ω ↦ ?_, ?_, ?_⟩
  · fin_cases ω <;> rfl
  all_goals norm_num [FinDist.expect_eq_sum, smul_eq_mul, FinDist.uniform_pmf,
    logFactor, endowment, withUnit, bondOnly, Fin.sum_univ_two]

/-- Selling the bond short would improve utility at the margin. Forbidding
short sales makes zero trade optimal even with strict overpricing. -/
theorem binding_short_sale :
    let e : ℝ × (Fin 2 → ℝ) := (1, fun _ ↦ 2)
    0 ∈ bondOnly.portfolioDemand e {θ | 0 ≤ θ ()} (logPreference FinDist.uniform 1) ∧
    FinDist.uniform.expect (logFactor 1 e) < bondOnly.price () ∧
    0 ∉ bondOnly.portfolioDemand e univ (logPreference FinDist.uniform 1) := by
  intro e
  have hlt : FinDist.uniform.expect (logFactor 1 e) < bondOnly.price () := by
    change FinDist.uniform.expect (fun _ : Fin 2 ↦ (1 : ℝ) * 1 / 2) < 3 / 4
    rw [FinDist.expect_const]
    norm_num
  refine ⟨?_, hlt, fun h ↦ ?_⟩
  · have hf : 0 ∈ bondOnly.feasiblePortfolios e {θ | 0 ≤ θ ()} := by
      simp [Market.feasiblePortfolios, e]
    have he : bondOnly.consumption e 0 = (1, fun _ ↦ 2) := bondOnly.consumption_zero e
    apply Market.mem_portfolioDemand_of_euler_le (a := 1) (b := fun _ ↦ 2⁻¹) hf zero_le_one
      strictConcaveOn_log_Ioi.concaveOn (fun _ ↦ strictConcaveOn_log_Ioi.concaveOn)
    · rw [he]
      simpa using Real.hasDerivAt_log one_ne_zero
    · intro ω
      rw [he]
      exact Real.hasDerivAt_log (by norm_num)
    · intro θ hθ
      change 0 ≤ θ () at hθ
      simp only [sub_zero, bondOnly_delivery, FinDist.expect_const]
      norm_num [Market.cost_apply, bondOnly, dotProduct]
      linarith
  · have hs := ((bondOnly.zero_mem_portfolioDemand_log_iff FinDist.uniform zero_le_one e).mp h).2.2
    have hd : bondOnly.delivery (Pi.single () 1) = 1 := by
      ext ω
      simp [bondOnly_delivery]
    rw [← hs.cost_eq_expect_of_delivery_one FinDist.uniform hd, Market.cost_single_one] at hlt
    exact (lt_irrefl _ hlt)

end MathEconLib.Examples.TwoState
