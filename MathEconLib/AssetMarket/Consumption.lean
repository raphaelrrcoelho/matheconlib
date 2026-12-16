/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.AssetMarket.Basic
public import MathEconLib.Choice.Maximizers
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Choice over portfolios

A portfolio exchanges its current cost for its future delivery. A household ranks
the resulting consumption plans. We allow constraints on holdings in addition to
strict positivity of consumption. No numerical
representation is required. Different portfolios may implement the same plan.

* `mem_portfolioDemand_iff` lifts every feasible implementation of an optimal plan.
* `eventually_mem_feasiblePortfolios` removes positivity from local variations in a
  finite state space. Restrictions on holdings still have to be checked.
-/

@[expose] public section

open Filter Topology MathEconLib.Preferences

namespace MathEconLib.AssetMarket.Market

variable {A Ω : Type*} [Fintype A] (M : Market A Ω) (e : ℝ × (Ω → ℝ))

/-- Dated consumption after an exact trade out of the endowment `e`. -/
noncomputable def consumption (θ : A → ℝ) : ℝ × (Ω → ℝ) :=
  (e.1 - M.cost θ, e.2 + M.delivery θ)

@[simp] theorem consumption_zero : M.consumption e 0 = e := by
  simp [consumption]

theorem consumption_add_smul (θ d : A → ℝ) (t : ℝ) :
    M.consumption e (θ + t • d) =
      ((M.consumption e θ).1 - t * M.cost d, (M.consumption e θ).2 + t • M.delivery d) := by
  simp only [consumption, map_add, map_smul, smul_eq_mul, sub_add_eq_sub_sub, add_assoc]

variable (S : Set (A → ℝ))

/-- Holdings in `S` financing strictly positive consumption today and in every state. -/
def feasiblePortfolios : Set (A → ℝ) :=
  {θ ∈ S | 0 < (M.consumption e θ).1 ∧ ∀ ω, 0 < (M.consumption e θ).2 ω}

/-- Portfolios maximizing the preference on dated consumption. -/
noncomputable def portfolioDemand (pref : Preference (ℝ × (Ω → ℝ))) : Set (A → ℝ) :=
  Choice.maximizers (pref.comap (M.consumption e)) (M.feasiblePortfolios e S)

/-- An optimizer in plan space induces all its feasible implementing portfolios. -/
theorem mem_portfolioDemand_iff (pref : Preference (ℝ × (Ω → ℝ))) (θ : A → ℝ) :
    θ ∈ M.portfolioDemand e S pref ↔ θ ∈ M.feasiblePortfolios e S ∧
      M.consumption e θ ∈ Choice.maximizers pref (M.consumption e '' M.feasiblePortfolios e S) :=
  Choice.mem_maximizers_comap_iff pref (M.consumption e)

/-- Two feasible portfolios financing the same consumption plan are chosen together. -/
theorem mem_portfolioDemand_congr (pref : Preference (ℝ × (Ω → ℝ))) {θ φ : A → ℝ}
    (hθ : θ ∈ M.feasiblePortfolios e S) (hφ : φ ∈ M.feasiblePortfolios e S)
    (h : M.consumption e θ = M.consumption e φ) :
    θ ∈ M.portfolioDemand e S pref ↔ φ ∈ M.portfolioDemand e S pref := by
  rw [M.mem_portfolioDemand_iff, M.mem_portfolioDemand_iff, h, and_iff_right hθ,
    and_iff_right hφ]

/-- For finitely many states, positivity persists along any sufficiently small
perturbation. The holding constraint can be one-sided. -/
theorem eventually_mem_feasiblePortfolios [Finite Ω] {θ : A → ℝ}
    (hθ : θ ∈ M.feasiblePortfolios e S) (d : A → ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, θ + t • d ∈ S → θ + t • d ∈ M.feasiblePortfolios e S := by
  have h₀ : ∀ᶠ t : ℝ in 𝓝 0, 0 < (M.consumption e θ).1 - t * M.cost d :=
    (continuous_const.sub (continuous_id.mul continuous_const)).continuousAt.eventually
      (lt_mem_nhds (by simpa using hθ.2.1))
  have h₁ : ∀ᶠ t : ℝ in 𝓝 0, ∀ ω,
      0 < (M.consumption e θ).2 ω + t * M.delivery d ω := by
    refine eventually_all.mpr fun ω ↦ ?_
    exact (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually
      (lt_mem_nhds (by simpa using hθ.2.2 ω))
  filter_upwards [h₀, h₁] with t ht hu hs
  refine ⟨hs, ?_⟩
  simpa only [consumption_add_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    And.intro ht hu

end MathEconLib.AssetMarket.Market
