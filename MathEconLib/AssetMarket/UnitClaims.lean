/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.AssetMarket.Basic

/-!
# Spanning by unit state claims

A unit claim pays one in a specified state and zero elsewhere. With finitely many
states, portfolios for these claims suffice to replicate any payoff. In an Arrow market
each unit claim is itself a traded asset. Its quote can be arbitrary, since completeness
depends only on what the assets deliver.

## Reference

Stephen F. LeRoy and Jan Werner (2014),
[Principles of Financial Economics](https://www.cambridge.org/core/books/principles-of-financial-economics/A69A74BDDD43DC8F4ABD031F7A3848D2),
2nd ed., complete markets and state securities.
-/

@[expose] public section

namespace MathEconLib.AssetMarket.Market

variable {A Ω : Type*} [DecidableEq Ω]

/-- One traded security per state, paying one only in that state. -/
noncomputable def arrow (q : Ω → ℝ) : Market Ω Ω where
  price := q
  payoff := 1

variable [Fintype Ω]

@[simp] theorem arrow_delivery (q : Ω → ℝ) :
    (arrow q).delivery = LinearMap.id := Matrix.mulVecLin_one

theorem arrow_cost_apply (q y : Ω → ℝ) : (arrow q).cost y = q ⬝ᵥ y := rfl

/-- An Arrow market is complete at every vector of quotes. -/
theorem isComplete_arrow (q : Ω → ℝ) : (arrow q).IsComplete := by
  rw [isComplete_iff_surjective, arrow_delivery]
  exact Function.surjective_id

variable [Fintype A] (M : Market A Ω)

/-- A constructive replication formula. Scale the hedge for each state by the payment
due in that state and add the resulting portfolios. -/
theorem delivery_sum_smul_of_delivery_single {θ : Ω → A → ℝ}
    (hθ : ∀ ω, M.delivery (θ ω) = Pi.single ω 1) (y : Ω → ℝ) :
    M.delivery (∑ ω, y ω • θ ω) = y := by
  rw [map_sum]
  simp_rw [map_smul, hθ, ← Pi.single_smul', smul_eq_mul, mul_one]
  exact LinearMap.sum_single_apply _ y

omit [Fintype Ω] in
/-- A finite-state market is complete exactly when it can deliver every unit claim. -/
theorem isComplete_iff_single_mem_marketed [Finite Ω] :
    M.IsComplete ↔ ∀ ω, Pi.single ω 1 ∈ M.marketed := by
  constructor
  · intro h ω
    exact M.isComplete_iff_surjective.mp h _
  · intro h
    let := Fintype.ofFinite Ω
    simp_rw [mem_marketed_iff] at h
    choose θ hθ using h
    exact M.isComplete_iff_surjective.mpr fun y ↦
      ⟨_, M.delivery_sum_smul_of_delivery_single hθ y⟩

end MathEconLib.AssetMarket.Market
