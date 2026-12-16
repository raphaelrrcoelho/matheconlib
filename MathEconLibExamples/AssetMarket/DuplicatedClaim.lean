/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.AssetMarket.UnitClaims

/-!
# A complete market with many replicating portfolios

Duplicate one state security in an Arrow market at the same price. Every payoff then
has an injective family of replicating portfolios indexed by the real numbers. All
portfolios in that family have exactly the Arrow cost.
-/

@[expose] public section

open MathEconLib.AssetMarket

namespace MathEconLib.Examples.DuplicatedClaim

variable {Ω : Type*} [DecidableEq Ω] (q : Ω → ℝ) (i : Ω)

/-- `some ω` trades the original security for `ω`. The extra asset `none` duplicates `i`. -/
noncomputable def market : Market (Option Ω) Ω where
  price a := q (a.getD i)
  payoff := Matrix.of fun ω a ↦ (Pi.single (a.getD i) 1 : Ω → ℝ) ω

variable [Fintype Ω]

theorem delivery_unit (a : Option Ω) :
    (market q i).delivery (Pi.single a 1) = Pi.single (a.getD i) 1 := by
  rw [Market.delivery_single_one]
  rfl

/-- Duplicating the asset leaves every unit claim attainable. -/
theorem complete : (market q i).IsComplete := by
  rw [Market.isComplete_iff_single_mem_marketed]
  exact fun ω ↦ ⟨_, delivery_unit q i (some ω)⟩

/-- Move any real amount between the two copies without changing delivery or cost. -/
theorem family (y : Ω → ℝ) :
    ∃ θ : ℝ → Option Ω → ℝ, Function.Injective θ ∧
      ∀ r, (market q i).delivery (θ r) = y ∧ (market q i).cost (θ r) = q ⬝ᵥ y := by
  let e : Option Ω → Option Ω → ℝ := fun a ↦ Pi.single a 1
  let v := ∑ ω, y ω • e (some ω)
  let d := e none - e (some i)
  have hv : (market q i).delivery v = y :=
    (market q i).delivery_sum_smul_of_delivery_single
      (θ := fun ω ↦ e (some ω)) (fun ω ↦ delivery_unit q i (some ω)) y
  have hp : (market q i).cost v = q ⬝ᵥ y := by
    unfold v e
    rw [map_sum]
    simp only [map_smul, Market.cost_single_one, smul_eq_mul, dotProduct]
    exact Finset.sum_congr rfl fun ω _ ↦ mul_comm (y ω) (q ω)
  have hd : (market q i).delivery d = 0 := by
    unfold d e
    rw [map_sub, delivery_unit, delivery_unit]
    exact sub_self _
  have hz : (market q i).cost d = 0 := by
    unfold d e
    rw [map_sub, Market.cost_single_one, Market.cost_single_one]
    exact sub_self _
  refine ⟨fun r ↦ v + r • d, ?_, fun r ↦ ?_⟩
  · intro r s h
    have he := congrFun (add_left_cancel h) none
    simpa [d, e, Pi.single_apply] using he
  · simp [map_add, map_smul, hv, hp, hd, hz]

/-- In particular, even the unit claim has two distinct replicating portfolios. -/
theorem distinct :
    ∃ θ η, θ ≠ η ∧ (market q i).delivery θ = Pi.single i 1 ∧
      (market q i).delivery η = Pi.single i 1 ∧ (market q i).cost θ = (market q i).cost η := by
  obtain ⟨θ, hi, h⟩ := family q i (Pi.single i 1)
  exact ⟨θ 0, θ 1, hi.ne zero_ne_one, (h 0).1, (h 1).1, (h 0).2.trans (h 1).2.symm⟩

end MathEconLib.Examples.DuplicatedClaim
