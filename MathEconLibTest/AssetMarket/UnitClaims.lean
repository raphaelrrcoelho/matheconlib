/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLib.AssetMarket.UnitClaims
import MathEconLibExamples.AssetMarket.DuplicatedClaim

/-!
# Checks for state claims and the Arrow market

Test the public statements, including the empty state space and a complete market
with distinct replicating portfolios.
-/

open MathEconLib AssetMarket

namespace MathEconLibTest.AssetMarket

variable {A Ω : Type*} [Fintype A] [Fintype Ω] [DecidableEq Ω]

example (M : Market A Ω) : M.IsComplete ↔ ∀ ω, Pi.single ω 1 ∈ M.marketed :=
  M.isComplete_iff_single_mem_marketed

example (M : Market A Ω) (θ : Ω → A → ℝ)
    (h : ∀ ω, M.delivery (θ ω) = Pi.single ω 1) (y : Ω → ℝ) :
    M.delivery (∑ ω, y ω • θ ω) = y :=
  M.delivery_sum_smul_of_delivery_single h y

example (q : Ω → ℝ) : (Market.arrow q).delivery = LinearMap.id :=
  Market.arrow_delivery q

example (q y : Ω → ℝ) : (Market.arrow q).cost y = q ⬝ᵥ y :=
  Market.arrow_cost_apply q y

example (q : Ω → ℝ) : (Market.arrow q).IsComplete := Market.isComplete_arrow q

example (M : Market A Empty) : M.IsComplete := by
  rw [Market.isComplete_iff_single_mem_marketed]
  exact fun ω ↦ Empty.elim ω

open MathEconLib.Examples.DuplicatedClaim

example (q : Bool → ℝ) :
    (market q true).IsComplete ∧ ∃ v w, v ≠ w ∧
      (market q true).delivery v = Pi.single true 1 ∧
      (market q true).delivery w = Pi.single true 1 ∧
      (market q true).cost v = (market q true).cost w :=
  ⟨complete q true, distinct q true⟩

example (q : Ω → ℝ) (i : Ω) (y : Ω → ℝ) :
    ∃ θ : ℝ → Option Ω → ℝ, Function.Injective θ ∧
      ∀ r, (market q i).delivery (θ r) = y ∧ (market q i).cost (θ r) = q ⬝ᵥ y :=
  family q i y

end MathEconLibTest.AssetMarket
