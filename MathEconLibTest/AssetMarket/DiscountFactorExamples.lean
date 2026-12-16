/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLibExamples.AssetMarket.DiscountFactor

/-!
# Discount factors with a null state

The worked market distinguishes pointwise from almost-sure agreement of pricing factors
and supplies a market with no arbitrage and no discount factor for the chosen prior.
-/

namespace MathEconLibTest.AssetMarket.DiscountFactor

open MathEconLib.Examples.NullState

example : ¬(quoted 0).NoArbitrage ∧
    ∃ m n, (∀ ω, 0 < m ω) ∧ (∀ ω, 0 < n ω) ∧
      (quoted 0).IsSDF prior m ∧ (quoted 0).IsSDF prior n ∧
      m ≠ n ∧ m =ᵐ[prior.toMeasure] n :=
  ⟨fun h ↦ h ⟨_, arbitrage⟩, two_positive_factors⟩

example : (quoted 1).NoArbitrage ∧ ¬∃ m, (quoted 1).IsSDF prior m :=
  noArbitrage_no_sdf

end MathEconLibTest.AssetMarket.DiscountFactor
