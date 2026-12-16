/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLib

/-!
# Checks for support, pricing and pointwise uniqueness

Check the pricing, support and uniqueness statements through the library umbrella.
-/

open MathEconLib AssetMarket Probability

namespace MathEconLibTest.AssetMarket.DiscountFactor

variable {A Ω : Type*} [Fintype A] [Fintype Ω] (M : Market A Ω) (p : FinDist Ω)

example (m : Ω → ℝ) : M.IsSDF p m ↔ M.IsStatePrice (p.pmf * m) :=
  M.isSDF_iff_isStatePrice p m

example : (∃ m, M.IsSDF p m) ↔ ∃ q, M.IsStatePrice q ∧ ∀ ω, p.pmf ω = 0 → q ω = 0 :=
  M.exists_isSDF_iff p

example (h : ∀ ω, 0 < p.pmf ω) : M.LawOfOnePrice ↔ ∃ m, M.IsSDF p m :=
  M.lawOfOnePrice_iff_exists_isSDF p h

example (h : ∀ ω, 0 < p.pmf ω) :
    M.NoArbitrage ↔ ∃ m, (∀ ω, 0 < m ω) ∧ M.IsSDF p m :=
  M.noArbitrage_iff_exists_pos_isSDF p h

example :
    (∃! m, (∀ ω, 0 < m ω) ∧ M.IsSDF p m) ↔
      (∀ ω, 0 < p.pmf ω) ∧ M.NoArbitrage ∧ M.IsComplete :=
  M.existsUnique_pos_isSDF_iff p

example : (∃! m, M.IsSDF p m) ↔ (∀ ω, 0 < p.pmf ω) ∧ M.LawOfOnePrice ∧ M.IsComplete :=
  M.existsUnique_isSDF_iff p

example (hp : ∀ ω, 0 < p.pmf ω) (h : M.NoArbitrage) (y : Ω → ℝ) :
    y ∈ M.marketed ↔ ∀ m n, (∀ ω, 0 < m ω) → M.IsSDF p m →
      (∀ ω, 0 < n ω) → M.IsSDF p n →
      p.expect (fun ω ↦ m ω * y ω) = p.expect (fun ω ↦ n ω * y ω) :=
  M.mem_marketed_iff_forall_pos_isSDF_eq p hp h y

example [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (h : M.IsComplete)
    {m n : Ω → ℝ} (hm : M.IsSDF p m) (hn : M.IsSDF p n) :
    m =ᵐ[p.toMeasure] n :=
  h.ae_eq_of_isSDF hm hn

example [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {V : Type*} (f g : Ω → V) :
    f =ᵐ[p.toMeasure] g ↔ Set.EqOn f g p.support :=
  p.ae_eq_iff_eqOn_support

example [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (m n : Ω → ℝ) :
    p.pmf * m = p.pmf * n ↔ m =ᵐ[p.toMeasure] n :=
  p.pmf_mul_eq_iff_ae_eq m n

end MathEconLibTest.AssetMarket.DiscountFactor
