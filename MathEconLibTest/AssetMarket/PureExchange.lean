/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLib

/-!
# Public API checks for dated trading and pure exchange

Check portfolio implementation, clearing and the Walrasian equilibrium equivalence.
-/

open MathEconLib AssetMarket Preferences RevealedPreference GeneralEquilibrium.PureExchange

namespace MathEconLibTest.AssetMarket.PureExchange

variable {A Ω I : Type*} [Fintype A] [Fintype I] {L : ℕ}

example (M : Market A Ω) (hc : M.IsComplete) (z : I → Ω → ℝ) (hz : ∑ i, z i = 0) :
    ∃ θ : I → A → ℝ, ∑ i, θ i = 0 ∧ ∀ i, M.delivery (θ i) = z i :=
  M.exists_clearing_portfolios hc z hz

example [Fintype Ω] (M : Market A Ω) (q : Ω → ℝ) (hq : M.IsStatePrice q)
    (a : ℝ) (z : Ω → ℝ) :
    (∃ θ, a + M.cost θ = 0 ∧ M.delivery θ = z) ↔ z ∈ M.marketed ∧ a + q ⬝ᵥ z = 0 :=
  M.exists_portfolio_iff hq a z

variable (N : Market A (Fin L)) (q : Bundle L)

example (hc : N.IsComplete) (hq : N.IsStatePrice q) (e : Bundle (L + 1))
    (x : Orthant (L + 1)) :
    x ∈ budgetSet e (Fin.cons 1 q) ↔
      ∃ θ, x.val 0 - e 0 + N.cost θ ≤ 0 ∧
        N.delivery θ = (fun s ↦ x.val s.succ - e s.succ) :=
  N.mem_budgetSet_iff_exists_portfolio hc hq e x

example (hc : N.IsComplete) (hq : N.IsStatePrice q) (hp : 0 ≤ q)
    {e : I → Bundle (L + 1)} (he : ∀ i, Nonnegative (e i))
    (P : I → CompletePreference (Orthant (L + 1))) (x : I → Orthant (L + 1)) :
    IsWalrasianEquilibrium e P (Fin.cons 1 q) x ↔
      (∃ θ : I → A → ℝ, ∑ i, θ i = 0 ∧ ∀ i,
        (x i).val 0 - e i 0 + N.cost (θ i) = 0 ∧
        N.delivery (θ i) = (fun s ↦ (x i).val s.succ - e i s.succ)) ∧
      ∀ i (y : Orthant (L + 1)) η, y.val 0 - e i 0 + N.cost η ≤ 0 →
        N.delivery η = (fun s ↦ y.val s.succ - e i s.succ) → (P i).le y (x i) :=
  N.isWalrasianEquilibrium_iff_portfolios hc hq hp he P x

end MathEconLibTest.AssetMarket.PureExchange
