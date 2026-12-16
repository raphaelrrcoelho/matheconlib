/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLib.AssetMarket.Consumption
import MathEconLib.AssetMarket.Euler
import MathEconLib.AssetMarket.Optimality
import MathEconLib.AssetMarket.LogViability
import MathEconLibExamples.AssetMarket.Households

/-!
# Checks for portfolio choice and log viability

The directional bound, sufficiency for convex restrictions, viability and household
agreement are pinned separately from the computations in the two-state economy.
-/

open Filter Topology Set MathEconLib AssetMarket Probability Preferences

namespace MathEconLibTest.AssetMarket.PortfolioChoice

variable {A Ω : Type*} [Fintype A] [Fintype Ω] (M : Market A Ω) (p : FinDist Ω)
  (e : ℝ × (Ω → ℝ)) (S : Set (A → ℝ)) (θ : A → ℝ)
  {β a : ℝ} {b : Ω → ℝ} {u : ℝ → ℝ} {v : Ω → ℝ → ℝ}

example (r : Preference (ℝ × (Ω → ℝ))) :
    θ ∈ M.portfolioDemand e S r ↔ θ ∈ M.feasiblePortfolios e S ∧
      M.consumption e θ ∈ Choice.maximizers r (M.consumption e '' M.feasiblePortfolios e S) :=
  M.mem_portfolioDemand_iff e S r θ

example (h : θ ∈ M.portfolioDemand e S (Preference.ofUtility (datedUtility p β u v)))
    (hu : HasDerivAt u a (M.consumption e θ).1)
    (hv : ∀ ω, HasDerivAt (v ω) (b ω) ((M.consumption e θ).2 ω)) (d : A → ℝ)
    (hd : ∀ᶠ t : ℝ in 𝓝[>] 0, θ + t • d ∈ S) :
    β * p.expect (fun ω ↦ b ω * M.delivery d ω) ≤ a * M.cost d :=
  Market.euler_le_of_mem_portfolioDemand h hu hv d hd

example (h : θ ∈ M.portfolioDemand e S (Preference.ofUtility (datedUtility p β u v)))
    (hu : HasDerivAt u a (M.consumption e θ).1)
    (hv : ∀ ω, HasDerivAt (v ω) (b ω) ((M.consumption e θ).2 ω)) (d : A → ℝ)
    (hd : ∀ᶠ t : ℝ in 𝓝 0, θ + t • d ∈ S) :
    β * p.expect (fun ω ↦ b ω * M.delivery d ω) = a * M.cost d :=
  Market.euler_eq_of_mem_portfolioDemand h hu hv d hd

example (hθ : θ ∈ M.feasiblePortfolios e S) (hS : Convex ℝ S)
    (hβ : 0 ≤ β) (cu : ConcaveOn ℝ (Ioi 0) u) (cv : ∀ ω, ConcaveOn ℝ (Ioi 0) (v ω))
    (hu : HasDerivAt u a (M.consumption e θ).1)
    (hv : ∀ ω, HasDerivAt (v ω) (b ω) ((M.consumption e θ).2 ω)) :
    θ ∈ M.portfolioDemand e S (Preference.ofUtility (datedUtility p β u v)) ↔
      ∀ φ ∈ S, β * p.expect (fun ω ↦ b ω * M.delivery (φ - θ) ω) ≤ a * M.cost (φ - θ) :=
  Market.mem_portfolioDemand_iff_euler_le hθ hS hβ cu cv hu hv

example (hβ : 0 < β) :
    logFactor β '' {e | 0 ∈ M.portfolioDemand e univ (logPreference p β)} =
      {m | (∀ ω, 0 < m ω) ∧ M.IsSDF p m} :=
  M.image_logFactor_eq p hβ

example (hp : ∀ ω, 0 < p.pmf ω) (hβ : 0 < β) :
    M.NoArbitrage ↔ ∃ e, 0 ∈ M.portfolioDemand e univ (logPreference p β) :=
  M.noArbitrage_iff_exists_log_noTrade p hp hβ

example (hp : ∀ ω, 0 < p.pmf ω) (hβ : 0 < β) (h : M.NoArbitrage) (y : Ω → ℝ) :
    y ∈ M.marketed ↔ ∀ e f,
      0 ∈ M.portfolioDemand e univ (logPreference p β) →
      0 ∈ M.portfolioDemand f univ (logPreference p β) →
      p.expect (fun ω ↦ logFactor β e ω * y ω) =
        p.expect (fun ω ↦ logFactor β f ω * y ω) :=
  M.mem_marketed_iff_forall_log_noTrade_eq p hp hβ h y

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
