/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLib

/-!
# Checks for state claims and the Arrow market

Check the public statements through the library umbrella, including completeness
of a market with an empty state space.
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

end MathEconLibTest.AssetMarket
