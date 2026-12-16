/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.AssetMarket.Optimality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# No arbitrage and logarithmic no-trade equilibria

Fix a belief and a positive time discount. By varying only the endowment, the
marginal rates of substitution of log households choosing zero trade trace out
exactly the strictly positive stochastic discount factors. One unit of current
consumption suffices. With full support this gives an equilibrium version of the
first fundamental theorem and a test of replication by household agreement.

The two households in the test jointly clear the market at zero holdings, even if
their valuations of a proposed claim differ. The claim is not yet available for trade.

## Reference

Stephen F. LeRoy and Jan Werner (2014),
[Principles of Financial Economics](https://www.cambridge.org/core/books/principles-of-financial-economics/A69A74BDDD43DC8F4ABD031F7A3848D2),
2nd ed., optimal portfolios and equilibrium.
-/

@[expose] public section

open Set MathEconLib.Preferences MathEconLib.Probability

namespace MathEconLib.AssetMarket

variable {Ω : Type*} [Fintype Ω]

/-- Common logarithmic preferences over dated plans. -/
noncomputable def logPreference (p : FinDist Ω) (β : ℝ) : Preference (ℝ × (Ω → ℝ)) :=
  Preference.ofUtility (datedUtility p β Real.log (fun _ ↦ Real.log))

/-- Discounted marginal utility ratios of a log household at consumption `c`. -/
noncomputable def logFactor (β : ℝ) (c : ℝ × (Ω → ℝ)) (ω : Ω) : ℝ :=
  β * c.1 / c.2 ω

namespace Market

variable {A : Type*} [Fintype A] (M : Market A Ω) (p : FinDist Ω) {β : ℝ}

/-- Log demand at any strictly positive plan is characterized by a pricing identity. -/
theorem mem_portfolioDemand_log_iff (hβ : 0 ≤ β) {e : ℝ × (Ω → ℝ)} {θ : A → ℝ}
    (hθ : θ ∈ M.feasiblePortfolios e univ) :
    θ ∈ M.portfolioDemand e univ (logPreference p β) ↔
      M.IsSDF p (logFactor β (M.consumption e θ)) := by
  have h₀ := hθ.2.1.ne'
  have h₁ := fun ω ↦ (hθ.2.2 ω).ne'
  unfold logPreference
  rw [mem_portfolioDemand_iff_isSDF hθ hβ strictConcaveOn_log_Ioi.concaveOn
    (fun _ ↦ strictConcaveOn_log_Ioi.concaveOn) (Real.hasDerivAt_log h₀)
    (fun ω ↦ Real.hasDerivAt_log (h₁ ω)) (inv_ne_zero h₀)]
  apply iff_of_eq
  congr 1
  ext ω
  simp only [logFactor, div_eq_mul_inv, inv_inv]
  ac_rfl

/-- The pricing identity at the endowment together with strict positivity exactly
characterizes the optimality of zero trade. -/
theorem zero_mem_portfolioDemand_log_iff (hβ : 0 ≤ β) (e : ℝ × (Ω → ℝ)) :
    0 ∈ M.portfolioDemand e univ (logPreference p β) ↔
      0 < e.1 ∧ (∀ ω, 0 < e.2 ω) ∧ M.IsSDF p (logFactor β e) := by
  constructor
  · intro h
    have hf := h.1
    have hs := (M.mem_portfolioDemand_log_iff p hβ hf).mp h
    rw [consumption_zero] at hs
    have hpos := hf.2
    rw [consumption_zero] at hpos
    exact ⟨hpos.1, hpos.2, hs⟩
  · rintro ⟨he, he', hs⟩
    have hf : 0 ∈ M.feasiblePortfolios e univ :=
      ⟨mem_univ _, by simpa only [consumption_zero] using And.intro he he'⟩
    exact (M.mem_portfolioDemand_log_iff p hβ hf).mpr (by rwa [consumption_zero])

/-- Construct a household for a given positive factor. Normalizing today's
endowment to one leaves tomorrow's consumption equal to `β / m`. -/
theorem zero_mem_portfolioDemand_of_isSDF (hβ : 0 < β)
    {m : Ω → ℝ} (hm : ∀ ω, 0 < m ω) (hs : M.IsSDF p m) :
    0 ∈ M.portfolioDemand (1, fun ω ↦ β / m ω) univ (logPreference p β) ∧
      logFactor β (1, fun ω ↦ β / m ω) = m := by
  have he : logFactor β (1, fun ω ↦ β / m ω) = m := by
    ext ω
    simp only [logFactor, mul_one]
    exact div_div_cancel₀ hβ.ne'
  rw [M.zero_mem_portfolioDemand_log_iff p hβ.le, he]
  exact ⟨⟨zero_lt_one, fun ω ↦ div_pos hβ (hm ω), hs⟩, rfl⟩

/-- Variation in endowments alone realizes the entire positive pricing set. -/
theorem image_logFactor_eq (hβ : 0 < β) :
    logFactor β '' {e | 0 ∈ M.portfolioDemand e univ (logPreference p β)} =
      {m | (∀ ω, 0 < m ω) ∧ M.IsSDF p m} := by
  ext m
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨h, h', hs⟩ := (M.zero_mem_portfolioDemand_log_iff p hβ.le e).mp he
    exact ⟨fun ω ↦ div_pos (mul_pos hβ h) (h' ω), hs⟩
  · rintro ⟨hm, hs⟩
    exact ⟨_, M.zero_mem_portfolioDemand_of_isSDF p hβ hm hs⟩

/-- The first fundamental theorem in terms of viable endowments, with a fixed
full-support belief and any positive discount. -/
theorem noArbitrage_iff_exists_log_noTrade (hp : ∀ ω, 0 < p.pmf ω) (hβ : 0 < β) :
    M.NoArbitrage ↔ ∃ e, 0 ∈ M.portfolioDemand e univ (logPreference p β) := by
  rw [M.noArbitrage_iff_exists_pos_isSDF p hp]
  change {m | (∀ ω, 0 < m ω) ∧ M.IsSDF p m}.Nonempty ↔ _
  rw [← M.image_logFactor_eq p hβ, Set.image_nonempty]
  rfl

/-- A claim is marketed exactly when every pair of no-trade households agrees on
its marginal value. Preferences, beliefs and the time discount are held fixed. -/
theorem mem_marketed_iff_forall_log_noTrade_eq
    (hp : ∀ ω, 0 < p.pmf ω) (hβ : 0 < β) (h : M.NoArbitrage) (y : Ω → ℝ) :
    y ∈ M.marketed ↔ ∀ e f,
      0 ∈ M.portfolioDemand e univ (logPreference p β) →
      0 ∈ M.portfolioDemand f univ (logPreference p β) →
      p.expect (fun ω ↦ logFactor β e ω * y ω) =
        p.expect (fun ω ↦ logFactor β f ω * y ω) := by
  constructor
  · rintro ⟨θ, rfl⟩ e f he hf
    have hs := fun g ↦ (M.zero_mem_portfolioDemand_log_iff p hβ.le g).mp
    exact ((hs e he).2.2 θ).symm.trans ((hs f hf).2.2 θ)
  · rw [M.mem_marketed_iff_forall_pos_isSDF_eq p hp h y]
    intro H m n hm sm hn sn
    obtain ⟨he, hem⟩ := M.zero_mem_portfolioDemand_of_isSDF p hβ hm sm
    obtain ⟨hf, hfn⟩ := M.zero_mem_portfolioDemand_of_isSDF p hβ hn sn
    simpa only [hem, hfn] using H _ _ he hf

end Market

end MathEconLib.AssetMarket
