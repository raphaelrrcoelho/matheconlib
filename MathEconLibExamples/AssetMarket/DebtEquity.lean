/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.AssetMarket.SplitClaim
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A debt issue completes a three-state market

A bond pays `(1,1,1)` and a firm pays `(0,1,2)`. Each costs one. Divide the firm into
debt with face value one and equity. Keeping the combined value at one, the split
market is arbitrage-free precisely for debt prices strictly between one half and one.
These are also exactly the values of debt under the positive state prices of the
original market. The original market is incomplete and the split market is complete.
-/

@[expose] public section

open MathEconLib.AssetMarket Set

namespace MathEconLib.Examples.DebtEquity

noncomputable def firm : Fin 3 → ℝ := ![0, 1, 2]
noncomputable def debt (ω : Fin 3) := min (firm ω) 1
noncomputable def equity (ω : Fin 3) := max (firm ω - 1) 0

/-- A unit bond and an unsplit firm. -/
noncomputable def bundled : Market Bool (Fin 3) where
  price _ := 1
  payoff := Matrix.of fun ω b ↦ if b then firm ω else 1

/-- A bond, the debt priced at `r` and the equity priced at `1-r`. -/
noncomputable def separated (r : ℝ) : Market (Fin 3) (Fin 3) where
  price := ![1, r, 1 - r]
  payoff := Matrix.of fun ω ↦ ![1, debt ω, equity ω]

theorem debt_equity : debt + equity = firm := Market.debt_add_equity firm 1

theorem bundled_menu : range bundled.payoff.col = insert firm {1} := by
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    cases a
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro (rfl | h)
    · exact ⟨true, rfl⟩
    · rw [mem_singleton_iff] at h
      exact ⟨false, h.symm⟩

theorem separated_menu (r : ℝ) :
    range (separated r).payoff.col = insert debt (insert equity {1}) := by
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    fin_cases a
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · simp only [mem_insert_iff, mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩

theorem span_after_split (r : ℝ) :
    (separated r).marketed = bundled.marketed ⊔ Submodule.span ℝ {debt} :=
  bundled.marketed_eq_sup_of_debt_equity (separated r) (K := 1) bundled_menu (separated_menu r)

/-- Buy the first payment in bonds, the first difference in debt and the second
difference in equity. -/
theorem complete (r : ℝ) : (separated r).IsComplete := by
  apply (separated r).isComplete_iff_surjective.mpr
  intro y
  refine ⟨![y 0, y 1 - y 0, y 2 - y 1], ?_⟩
  ext ω
  fin_cases ω <;> norm_num [Market.delivery_apply, separated, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, debt, equity, firm]

/-- Candidate state prices parametrized by the value assigned to debt. -/
noncomputable def weights (r : ℝ) : Fin 3 → ℝ := ![1 - r, 2 * r - 1, 1 - r]

theorem price_bundled (r : ℝ) : bundled.IsStatePrice (weights r) := by
  rw [Market.isStatePrice_iff_forall_asset]
  intro a
  cases a <;> norm_num [bundled, weights, Matrix.col, dotProduct, Fin.sum_univ_three, firm] <;> ring

theorem price_separated (r : ℝ) : (separated r).IsStatePrice (weights r) := by
  rw [Market.isStatePrice_iff_forall_asset]
  intro a
  fin_cases a <;> norm_num [separated, weights, Matrix.col, dotProduct, Fin.sum_univ_three,
    debt, equity, firm] <;> ring

theorem value_debt (r : ℝ) : weights r ⬝ᵥ debt = r := by
  norm_num [weights, dotProduct, Fin.sum_univ_three, debt, firm]
  ring

theorem positive_iff (r : ℝ) : (∀ ω, 0 < weights r ω) ↔ 1 / 2 < r ∧ r < 1 := by
  constructor
  · intro h
    have h₀ : 0 < 1 - r := h 0
    have h₁ : 0 < 2 * r - 1 := h 1
    constructor <;> linarith
  · rintro ⟨hl, hu⟩ ω
    fin_cases ω <;> simp [weights] <;> linarith

/-- Strict positivity fails at each endpoint, even though the two leg quotes still
sum to the firm quote. -/
theorem noArbitrage_iff (r : ℝ) :
    (separated r).NoArbitrage ↔ 1 / 2 < r ∧ r < 1 := by
  rw [(separated r).noArbitrage_iff_exists_pos_isStatePrice, ← positive_iff]
  constructor
  · rintro ⟨q, hq, hp⟩
    have h := (separated r).lawOfOnePrice_iff_exists_isStatePrice.mpr ⟨q, hp⟩
    have hu := ((separated r).isComplete_iff_existsUnique_isStatePrice h).mp (complete r)
    exact hu.unique hp (price_separated r) ▸ hq
  · exact fun h ↦ ⟨_, h, price_separated r⟩

/-- The very same interval can be read off without splitting the firm. -/
theorem value_interval (r : ℝ) :
    (∃ q, (∀ ω, 0 < q ω) ∧ bundled.IsStatePrice q ∧ q ⬝ᵥ debt = r) ↔
      1 / 2 < r ∧ r < 1 := by
  constructor
  · rintro ⟨q, hq, hp, hd⟩
    have h := bundled.isStatePrice_iff_forall_asset q |>.mp hp
    have hb := h false
    have hf := h true
    norm_num [bundled, Matrix.col, dotProduct, Fin.sum_univ_three, firm, debt] at hb hf hd
    constructor <;> linarith [hq 0, hq 1, hq 2]
  · exact fun h ↦ ⟨_, (positive_iff r).mpr h, price_bundled r, value_debt r⟩

/-- The original price equations do not determine the value of this particular debt. -/
theorem debt_not_marketed : debt ∉ bundled.marketed := by
  obtain ⟨p, hp, hp', hv⟩ := (value_interval (2 / 3)).mpr (by norm_num)
  obtain ⟨q, hq, hq', hw⟩ := (value_interval (3 / 4)).mpr (by norm_num)
  intro h
  have he := (bundled.mem_marketed_iff_forall_pos_isStatePrice_eq ⟨p, hp, hp'⟩ debt).mp h
    p q hp hp' hq hq'
  rw [hv, hw] at he
  norm_num at he

theorem incomplete : ¬bundled.IsComplete := by
  intro h
  apply debt_not_marketed
  rw [show bundled.marketed = ⊤ from h]
  exact Submodule.mem_top

/-- The split strictly enlarges attainable payoffs, at every quote. -/
theorem strict_span (r : ℝ) : bundled.marketed < (separated r).marketed := by
  refine lt_of_le_of_ne (by rw [span_after_split]; exact le_sup_left) ?_
  exact fun h ↦ debt_not_marketed
    ((bundled.marketed_eq_iff_of_split (separated r) bundled_menu
      (separated_menu r) debt_equity).mp h.symm)

end MathEconLib.Examples.DebtEquity
