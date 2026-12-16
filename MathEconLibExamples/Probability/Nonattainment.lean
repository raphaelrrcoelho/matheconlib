/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.ForMathlib.Probability.ReplicatingMartingale
public import MathEconLibExamples.Probability.ContinuousTrading
import Mathlib.Tactic.NormNum

/-!
# A least covering cost that no pricing law attains

In the two-state market with a flat price, a ticket on one state is worth one
half under the reference law. It costs one to cover but cannot be replicated
at any cost. Every equivalent valuation can be increased while preserving the
local martingale property.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MathEconLib.Examples.InterpolatedPrice

/-- In the flat market the reference probability itself is a pricing law. -/
public theorem flat_law (j) :
    Locally (fun Y ↦ Martingale Y information law) information (asset 0 j) law := by
  have he : asset 0 j = fun _ _ ↦ (1 : ℝ) := by
    ext t ω
    simp [asset]
  rw [he]
  exact Locally.of_prop (martingale_const _ _ _)

/-- At any proposed replicating cost all valuations would agree. The reference
mean and the least upper bound differ. -/
public theorem ticket_not_replicable (a : ℝ) :
    ¬BoundedReplication information law (localizedGains information (asset 0))
      (fun ω ↦ ticket ω - a) := by
  rw [boundedReplication_iff_forall_local_martingales (adapted 0) (continuous 0)
    ((noFreeLunch_iff 0).mpr rfl) ticket a]
  intro h
  have ha := h law inferInstance Measure.AbsolutelyContinuous.rfl
    Measure.AbsolutelyContinuous.rfl flat_law
  have hu := (ticket_upper_bound a).mp (fun Q hi hq hp hm ↦ (h Q hi hq hp hm).le)
  rw [← ha, ticket_mean] at hu
  norm_num at hu

/-- No valuation of the ticket is maximal among equivalent pricing laws. -/
public theorem ticket_improvable {Q : Measure Bool} [IsProbabilityMeasure Q]
    (hqp : Q ≪ law) (hpq : law ≪ Q)
    (h : ∀ j, Locally (fun Y ↦ Martingale Y information Q) information (asset 0 j) Q) :
    ∃ R : Measure Bool, IsProbabilityMeasure R ∧ R ≪ law ∧ law ≪ R ∧
      (∀ j, Locally (fun Y ↦ Martingale Y information R) information (asset 0 j) R) ∧
      (∫ ω, ticket ω ∂Q) < ∫ ω, ticket ω ∂R := by
  by_contra! hmax
  exact ticket_not_replicable _ (boundedReplication_of_maximal_valuation (adapted 0)
    (continuous 0) hqp hpq h ticket _ rfl hmax)

/-- Every valuation is strictly less than the least covering cost. -/
public theorem ticket_lt_cover {Q : Measure Bool} [IsProbabilityMeasure Q]
    (hqp : Q ≪ law) (hpq : law ≪ Q)
    (h : ∀ j, Locally (fun Y ↦ Martingale Y information Q) information (asset 0 j) Q) :
    (∫ ω, ticket ω ∂Q) < 1 := by
  obtain ⟨R, hi, hrp, hpr, hm, he⟩ := ticket_improvable hqp hpq h
  exact he.trans_le ((ticket_upper_bound 1).mpr le_rfl R hi hrp hpr hm)

end MathEconLib.Examples.InterpolatedPrice
