/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLibExamples.AssetMarket.DebtEquity
import Mathlib.Tactic.NormNum

/-!
# Debt and equity pricing regressions

Check the change in marketed span and the two excluded prices in the three-state market.
-/

namespace MathEconLibTest.AssetMarket.Split

open MathEconLib.Examples.DebtEquity

example (r : ℝ) : ¬bundled.IsComplete ∧ (separated r).IsComplete ∧
    bundled.marketed < (separated r).marketed :=
  ⟨incomplete, complete r, strict_span r⟩

example (r : ℝ) :
    (separated r).NoArbitrage ↔
    ∃ q, (∀ ω, 0 < q ω) ∧ bundled.IsStatePrice q ∧ q ⬝ᵥ debt = r :=
  (noArbitrage_iff r).trans (value_interval r).symm

example : ¬(separated (1 / 2)).NoArbitrage ∧ (separated (3 / 4)).NoArbitrage ∧
    ¬(separated 1).NoArbitrage := by
  norm_num [noArbitrage_iff]

end MathEconLibTest.AssetMarket.Split
