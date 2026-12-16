/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.AssetMarket.Pricing
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Splitting a security

Replace one security by two whose payments sum to the old payment, retaining the other
payoff columns. The marketed subspace grows by at most the span of one of the two legs.
It stays fixed precisely when that leg was already attainable. With positive state
prices for the old menu, this is exactly the case when that menu pins down the leg's price.

A single linear price on the new marketed subspace values the old payoff as the sum
of the two new values. Comparing quotes across menus requires a common valuation.

## Reference

Franco Modigliani and Merton H. Miller (1958),
[The Cost of Capital, Corporation Finance and the Theory of Investment](https://www.jstor.org/stable/1809766).
The result here concerns a split of a fixed payoff and its span, with no taxes or
default costs.
-/

@[expose] public section

open Set Submodule

namespace MathEconLib.AssetMarket.Market

variable {A B Ω : Type*} [Fintype A] [Fintype B] (M : Market A Ω) (N : Market B Ω)

/-- Marketed payoffs are the span of the individual security payoffs. -/
theorem marketed_eq_span : M.marketed = span ℝ (range M.payoff.col) :=
  M.payoff.range_mulVecLin

variable {C : Set (Ω → ℝ)} {X d e : Ω → ℝ}

/-- Replace column `X` by columns `d` and `e`, keeping the other payoffs `C`.
This formulation permits reindexing and duplicate securities. -/
theorem marketed_eq_sup_of_split
    (hold : range M.payoff.col = insert X C) (hnew : range N.payoff.col = insert d (insert e C))
    (hs : d + e = X) :
    N.marketed = M.marketed ⊔ span ℝ {d} := by
  have hd : d ∈ N.marketed := by
    rw [marketed_eq_span, hnew]
    exact subset_span (mem_insert ..)
  have he : e ∈ N.marketed := by
    rw [marketed_eq_span, hnew]
    exact subset_span (mem_insert_of_mem _ (mem_insert ..))
  have hx : X ∈ M.marketed := by
    rw [marketed_eq_span, hold]
    exact subset_span (mem_insert ..)
  apply le_antisymm
  · rw [N.marketed_eq_span, hnew, span_le]
    intro y hy
    have hd' : d ∈ M.marketed ⊔ span ℝ {d} :=
      (le_sup_right : span ℝ {d} ≤ M.marketed ⊔ span ℝ {d}) (subset_span (mem_singleton _))
    have hl : M.marketed ≤ M.marketed ⊔ span ℝ {d} := le_sup_left
    rcases mem_insert_iff.mp hy with rfl | hy
    · exact hd'
    rcases mem_insert_iff.mp hy with rfl | hy
    · rw [← hs] at hx
      simpa using (M.marketed ⊔ span ℝ {d}).sub_mem (hl hx) hd'
    · apply hl
      rw [marketed_eq_span, hold]
      exact subset_span (mem_insert_of_mem _ hy)
  · refine sup_le ?_ ((span_singleton_le_iff_mem _ _).mpr hd)
    rw [M.marketed_eq_span, hold, span_le]
    intro y hy
    rcases mem_insert_iff.mp hy with h | h
    · rw [h, ← hs]
      exact N.marketed.add_mem hd he
    · rw [N.marketed_eq_span, hnew]
      exact subset_span (mem_insert_of_mem _ (mem_insert_of_mem _ h))

/-- A split preserves all attainable payoffs exactly when the old menu spans one leg. -/
theorem marketed_eq_iff_of_split
    (hold : range M.payoff.col = insert X C) (hnew : range N.payoff.col = insert d (insert e C))
    (hs : d + e = X) :
    N.marketed = M.marketed ↔ d ∈ M.marketed := by
  rw [M.marketed_eq_sup_of_split N hold hnew hs, sup_eq_left, span_singleton_le_iff_mem]

/-- The pointwise split of a cash flow into debt of face value `K` and residual equity.
The payoff identity itself needs no sign restrictions. -/
theorem debt_add_equity (X : Ω → ℝ) (K : ℝ) :
    (fun ω ↦ min (X ω) K) + (fun ω ↦ max (X ω - K) 0) = X := by
  funext ω
  rw [Pi.add_apply]
  rcases le_total (X ω) K with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), add_sub_cancel]

/-- For nonnegative assets and face value, the debt and equity legs are nonnegative
and neither pays more than the firm. -/
theorem debt_equity_bounds {K : ℝ} (hX : 0 ≤ X) (hK : 0 ≤ K) (ω : Ω) :
    0 ≤ min (X ω) K ∧ min (X ω) K ≤ X ω ∧
    0 ≤ max (X ω - K) 0 ∧ max (X ω - K) 0 ≤ X ω :=
  ⟨le_min (hX ω) hK, min_le_left .., le_max_right ..,
    max_le (sub_le_self _ hK) (hX ω)⟩

/-- Splitting a firm into debt and equity adds just the debt direction to the span. -/
theorem marketed_eq_sup_of_debt_equity {K : ℝ}
    (hold : range M.payoff.col = insert X C)
    (hnew : range N.payoff.col = insert (fun ω ↦ min (X ω) K)
      (insert (fun ω ↦ max (X ω - K) 0) C)) :
    N.marketed = M.marketed ⊔ span ℝ {fun ω ↦ min (X ω) K} :=
  M.marketed_eq_sup_of_split N hold hnew (debt_add_equity X K)

/-- The new price functional values the old payment as the sum of the two leg prices. -/
theorem price_split (π : N.marketed →ₗ[ℝ] ℝ)
    (hd : d ∈ N.marketed) (he : e ∈ N.marketed) (hs : d + e = X) :
    π ⟨X, hs ▸ N.marketed.add_mem hd he⟩ = π ⟨d, hd⟩ + π ⟨e, he⟩ := by
  rw [← map_add]
  exact congrArg π (Subtype.ext hs.symm)

variable [Fintype Ω]

/-- Under no arbitrage the old quotes determine the price of the split leg exactly
when the split preserves the payoff span. -/
theorem marketed_eq_iff_price_agreement_of_split (hna : M.NoArbitrage)
    (hold : range M.payoff.col = insert X C) (hnew : range N.payoff.col = insert d (insert e C))
    (hs : d + e = X) :
    N.marketed = M.marketed ↔ ∀ p q, (∀ ω, 0 < p ω) → M.IsStatePrice p →
      (∀ ω, 0 < q ω) → M.IsStatePrice q → p ⬝ᵥ d = q ⬝ᵥ d :=
  (M.marketed_eq_iff_of_split N hold hnew hs).trans
    (M.mem_marketed_iff_forall_pos_isStatePrice_eq
      (M.noArbitrage_iff_exists_pos_isStatePrice.mp hna) d)

/-- If one vector prices both menus, the cost of the unsplit position equals the sum
of the two costs after the split. -/
theorem cost_eq_add_of_common_statePrice {q : Ω → ℝ} (hp : M.IsStatePrice q)
    (hp' : N.IsStatePrice q) {θ : A → ℝ} {η ξ : B → ℝ}
    (hs : N.delivery η + N.delivery ξ = M.delivery θ) :
    M.cost θ = N.cost η + N.cost ξ := by
  rw [hp θ, hp' η, hp' ξ, ← hs, dotProduct_add]

end MathEconLib.AssetMarket.Market
