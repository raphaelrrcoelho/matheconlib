/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLibExamples.AssetMarket.PureExchange

/-!
# Dated exchange regressions

Test a slack budget and multiple clearing portfolios in the worked economy.
-/

open MathEconLib RevealedPreference GeneralEquilibrium.PureExchange

namespace MathEconLibTest.AssetMarket.PureExchange

open MathEconLib.Examples.DatedExchange

example : slack ∈ budgetSet 1 (Fin.cons 1 (1 : Bundle 1)) ∧
    ¬∃ θ, slack.val 0 - 1 + market.cost θ = 0 ∧
      market.delivery θ = (fun s ↦ slack.val s.succ - 1) :=
  slack_budget

example :
    ∃ f : ℝ → Fin 2 → Fin 2 → ℝ, Function.Injective f ∧
      ∀ r, ∑ i, f r i = 0 ∧ ∀ i,
        (allocation i).val 0 - 1 + market.cost (f r i) = 0 ∧
        market.delivery (f r i) = (fun s ↦ (allocation i).val s.succ - 1) :=
  many_implementations

end MathEconLibTest.AssetMarket.PureExchange
