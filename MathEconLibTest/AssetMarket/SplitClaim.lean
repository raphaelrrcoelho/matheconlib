/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLib

/-!
# Public API checks for security splits

Check the marketed subspace and valuation results through the library umbrella.
-/

open MathEconLib.AssetMarket Set

namespace MathEconLibTest.AssetMarket.Split

variable {A B Ω : Type*} [Fintype A] [Fintype B] (M : Market A Ω) (N : Market B Ω)
    {C : Set (Ω → ℝ)} {X d e : Ω → ℝ}

example (h : range M.payoff.col = insert X C)
    (g : range N.payoff.col = insert d (insert e C)) (hs : d + e = X) :
    N.marketed = M.marketed ⊔ Submodule.span ℝ {d} :=
  M.marketed_eq_sup_of_split N h g hs

example (h : range M.payoff.col = insert X C)
    (g : range N.payoff.col = insert d (insert e C)) (hs : d + e = X) :
    N.marketed = M.marketed ↔ d ∈ M.marketed :=
  M.marketed_eq_iff_of_split N h g hs

example (π : N.marketed →ₗ[ℝ] ℝ) (hd : d ∈ N.marketed) (he : e ∈ N.marketed) (hs : d + e = X) :
    π ⟨X, hs ▸ N.marketed.add_mem hd he⟩ = π ⟨d, hd⟩ + π ⟨e, he⟩ :=
  N.price_split π hd he hs

example [Fintype Ω] (hna : M.NoArbitrage)
    (h : range M.payoff.col = insert X C) (g : range N.payoff.col = insert d (insert e C))
    (hs : d + e = X) :
    N.marketed = M.marketed ↔ ∀ p q, (∀ ω, 0 < p ω) → M.IsStatePrice p →
      (∀ ω, 0 < q ω) → M.IsStatePrice q → p ⬝ᵥ d = q ⬝ᵥ d :=
  M.marketed_eq_iff_price_agreement_of_split N hna h g hs

end MathEconLibTest.AssetMarket.Split
