/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.AssetMarket.Euler
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Sufficiency and constrained portfolio demand

At a given feasible portfolio the derivatives of concave felicities support utility
globally. Hence a system of Euler inequalities over all alternatives suffices, even
for a nonconvex restriction on holdings. For convex restrictions the inequalities
are also necessary. With unrestricted trading they reduce to marginal-utility pricing.
-/

@[expose] public section

open Filter Topology Set MathEconLib.Preferences MathEconLib.Probability

namespace MathEconLib.AssetMarket.Market

private theorem felicity_bound {f : ℝ → ℝ} {x y a : ℝ}
    (hc : ConcaveOn ℝ (Ioi 0) f) (hd : HasDerivAt f a x)
    (hx : 0 < x) (hy : 0 < y) : f y - f x ≤ a * (y - x) := by
  rcases lt_trichotomy x y with h | rfl | h
  · have hs := hc.neg.le_slope_of_hasDerivAt hx hy h hd.neg
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    simp only [Pi.neg_apply] at hs
    linarith
  · simp
  · have hs := hc.neg.slope_le_of_hasDerivAt hy hx h hd.neg
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    simp only [Pi.neg_apply] at hs
    linarith

variable {A Ω : Type*} [Fintype A] [Fintype Ω] {M : Market A Ω}
  {e : ℝ × (Ω → ℝ)} {S : Set (A → ℝ)} {θ : A → ℝ} {p : FinDist Ω}
  {β : ℝ} {u : ℝ → ℝ} {v : Ω → ℝ → ℝ} {a : ℝ} {b : Ω → ℝ}

/-- A supporting marginal-utility bound gives global optimality without any
convexity assumption on the holding restriction. -/
theorem mem_portfolioDemand_of_euler_le
    (hθ : θ ∈ M.feasiblePortfolios e S)
    (hβ : 0 ≤ β) (cu : ConcaveOn ℝ (Ioi 0) u) (cv : ∀ ω, ConcaveOn ℝ (Ioi 0) (v ω))
    (hu : HasDerivAt u a (M.consumption e θ).1)
    (hv : ∀ ω, HasDerivAt (v ω) (b ω) ((M.consumption e θ).2 ω))
    (he : ∀ φ ∈ S, β * p.expect (fun ω ↦ b ω * M.delivery (φ - θ) ω) ≤ a * M.cost (φ - θ)) :
    θ ∈ M.portfolioDemand e S (Preference.ofUtility (datedUtility p β u v)) := by
  refine ⟨hθ, fun ⦃φ⦄ hφ ↦ ?_⟩
  change datedUtility p β u v (M.consumption e φ) ≤ datedUtility p β u v (M.consumption e θ)
  have h₀ := felicity_bound cu hu hθ.2.1 hφ.2.1
  have h₁ : p.expect (fun ω ↦ v ω ((M.consumption e φ).2 ω)) -
      p.expect (fun ω ↦ v ω ((M.consumption e θ).2 ω)) ≤
      p.expect (fun ω ↦ b ω * M.delivery (φ - θ) ω) := by
    rw [← FinDist.expect_sub]
    refine p.expect_mono _ _ fun ω ↦ ?_
    simpa only [consumption, Pi.add_apply, add_sub_add_left_eq_sub, map_sub, Pi.sub_apply]
      using felicity_bound (cv ω) (hv ω) (hθ.2.2 ω) (hφ.2.2 ω)
  have h₂ := (mul_le_mul_of_nonneg_left h₁ hβ).trans (he φ hφ.1)
  rw [map_sub] at h₂
  unfold datedUtility
  simp only [consumption] at h₀ h₂ ⊢
  linarith

/-- Under a convex trading constraint it suffices to test the marginal cost of
moving toward each permitted position, even ones that would exhaust the endowment. -/
theorem mem_portfolioDemand_iff_euler_le
    (hθ : θ ∈ M.feasiblePortfolios e S) (hS : Convex ℝ S)
    (hβ : 0 ≤ β) (cu : ConcaveOn ℝ (Ioi 0) u) (cv : ∀ ω, ConcaveOn ℝ (Ioi 0) (v ω))
    (hu : HasDerivAt u a (M.consumption e θ).1)
    (hv : ∀ ω, HasDerivAt (v ω) (b ω) ((M.consumption e θ).2 ω)) :
    θ ∈ M.portfolioDemand e S (Preference.ofUtility (datedUtility p β u v)) ↔
      ∀ φ ∈ S, β * p.expect (fun ω ↦ b ω * M.delivery (φ - θ) ω) ≤ a * M.cost (φ - θ) := by
  refine ⟨fun h φ hφ ↦ ?_, mem_portfolioDemand_of_euler_le hθ hβ cu cv hu hv⟩
  apply euler_le_of_mem_portfolioDemand h hu hv
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (zero_lt_one' ℝ)).filter_mono
    nhdsWithin_le_nhds] with t ht ht'
  rw [show θ + t • (φ - θ) = (1 - t) • θ + t • φ by module]
  exact hS hθ.1 hφ (sub_nonneg.mpr ht'.le) (le_of_lt ht) (sub_add_cancel 1 t)

/-- For a feasible portfolio with nonzero current marginal utility, unrestricted
optimality is equivalent to pricing by discounted marginal utility ratios. -/
theorem mem_portfolioDemand_iff_isSDF
    (hθ : θ ∈ M.feasiblePortfolios e univ)
    (hβ : 0 ≤ β) (cu : ConcaveOn ℝ (Ioi 0) u) (cv : ∀ ω, ConcaveOn ℝ (Ioi 0) (v ω))
    (hu : HasDerivAt u a (M.consumption e θ).1)
    (hv : ∀ ω, HasDerivAt (v ω) (b ω) ((M.consumption e θ).2 ω)) (ha : a ≠ 0) :
    θ ∈ M.portfolioDemand e univ (Preference.ofUtility (datedUtility p β u v)) ↔
      M.IsSDF p (fun ω ↦ β * b ω / a) := by
  refine ⟨fun h ↦ isSDF_of_mem_portfolioDemand h hu hv ha
    (fun _ ↦ Eventually.of_forall fun _ ↦ mem_univ _), fun h ↦ ?_⟩
  apply mem_portfolioDemand_of_euler_le hθ hβ cu cv hu hv
  exact fun φ _ ↦ ((M.isSDF_marginal_iff p β ha b).mp h (φ - θ)).le

end MathEconLib.AssetMarket.Market
