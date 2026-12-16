/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.AssetMarket.DiscountFactor
public import MathEconLib.Probability.FinDist.Measure

/-!
# Equality of discount factors under the induced measure

The finite support criterion gives almost-sure uniqueness for any two pricing factors
of a complete market, even if the reference law assigns zero mass to some states.
-/

open MeasureTheory

namespace MathEconLib

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

namespace AssetMarket.Market

open Probability

/-- Completeness implies uniqueness up to null states for any law under which the
pricing equation has solutions. No sign condition is needed. -/
public theorem IsComplete.ae_eq_of_isSDF {A : Type*} [Fintype A] {M : Market A Ω}
    (h : M.IsComplete) {p : FinDist Ω} {m n : Ω → ℝ}
    (hm : M.IsSDF p m) (hn : M.IsSDF p n) : m =ᵐ[p.toMeasure] n := by
  have hq := (M.isSDF_iff_isStatePrice p m).mp hm
  have hr := (M.isSDF_iff_isStatePrice p n).mp hn
  have hl := M.lawOfOnePrice_iff_exists_isStatePrice.mpr ⟨_, hq⟩
  exact (p.pmf_mul_eq_iff_ae_eq m n).mp
    (((M.isComplete_iff_existsUnique_isStatePrice hl).mp h).unique hq hr)

end AssetMarket.Market

end MathEconLib
