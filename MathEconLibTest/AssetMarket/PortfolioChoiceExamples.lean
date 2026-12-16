/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLibExamples.AssetMarket.Households

/-!
# Household portfolio choice regressions

Check clearing and the change in the bond price, including a binding short-sale restriction.
-/

open Set MathEconLib AssetMarket Probability

namespace MathEconLibTest.AssetMarket.PortfolioChoice

open MathEconLib.Examples.TwoState

example : ∀ i, 0 ∈ bondOnly.portfolioDemand (endowment i) univ (logPreference FinDist.uniform 1) :=
  noTrade.2

example : ∑ i, position i = 0 ∧ ∀ i, position i ∈ withUnit.portfolioDemand (endowment i) univ
    (logPreference FinDist.uniform 1) :=
  trade

example : withUnit.price 0 < bondOnly.price () := bond_price_falls.2.2

example : 0 ∉ bondOnly.portfolioDemand (1, fun _ ↦ 2) univ (logPreference FinDist.uniform 1) :=
  binding_short_sale.2.2

end MathEconLibTest.AssetMarket.PortfolioChoice
