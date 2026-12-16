/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLibExamples.AssetMarket.DuplicatedClaim

/-!
# Replication with a duplicated security

Check completeness and the family of distinct portfolios replicating a given claim
at the same cost.
-/

namespace MathEconLibTest.AssetMarket

open MathEconLib.Examples.DuplicatedClaim

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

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
