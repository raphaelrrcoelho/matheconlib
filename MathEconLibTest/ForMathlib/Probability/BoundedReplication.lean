/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLibExamples.Probability.Nonattainment

/-!
# Continuous-time completeness and bounded replication

Test the hypotheses on the unit interval and keep the ticket's upper price
distinct from an attained maximum.
-/

open MeasureTheory ProbabilityTheory MathEconLib.Examples.InterpolatedPrice
open scoped ENNReal

namespace MathEconLibTest.BoundedReplication

variable {Ω J : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration unitInterval m} {S : J → unitInterval → Ω → ℝ}
    (ha : ∀ j, StronglyAdapted 𝓕 (S j)) (hc : ∀ j ω, Continuous (fun t ↦ S j t ω))

include ha hc

example (h : NoFreeLunchVanishingRisk 𝓕 P (localizedGains 𝓕 S)) (f : Lp ℝ ∞ P) (a : ℝ) :
    BoundedReplication 𝓕 P (localizedGains 𝓕 S) (fun ω ↦ f ω - a) ↔
    ∀ Q : Measure Ω, IsProbabilityMeasure Q → Q ≪ P → P ≪ Q →
      (∀ j, Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 (S j) Q) → (∫ ω, f ω ∂Q) = a :=
  boundedReplication_iff_forall_local_martingales ha hc h f a

example :
    (∃! Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ j, Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 (S j) Q) ↔
    NoFreeLunchVanishingRisk 𝓕 P (localizedGains 𝓕 S) ∧
    ∀ f : Lp ℝ ∞ P, ∃ a : ℝ,
      BoundedReplication 𝓕 P (localizedGains 𝓕 S) (fun ω ↦ f ω - a) :=
  existsUnique_equivalent_local_martingale_iff_boundedReplication ha hc

omit [IsProbabilityMeasure P] in
example (g : Ω → ℝ) (h : BoundedReplication 𝓕 P (localizedGains 𝓕 S) g) :
    ∃ X : unitInterval → Ω → ℝ, StronglyAdapted 𝓕 X ∧ X ⊥ = 0 ∧ X ⊤ =ᵐ[P] g ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
      ∀ Q : Measure Ω, IsProbabilityMeasure Q → Q ≪ P →
        (∀ j, Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 (S j) Q) →
        ∀ t, Q[g | 𝓕 t] =ᵐ[Q] X t :=
  h.exists_condExp_version ha hc

omit ha hc in
example : ∀ a : ℝ, ¬BoundedReplication information law (localizedGains information (asset 0))
    (fun ω ↦ ticket ω - a) := ticket_not_replicable

omit ha hc in
example : ∃ Q : Measure Bool, IsProbabilityMeasure Q ∧ Q ≪ law ∧ law ≪ Q ∧
    (∀ j, Locally (fun Y ↦ Martingale Y information Q) information (asset 0 j) Q) ∧
    1 / 2 < (∫ ω, ticket ω ∂Q) ∧ (∫ ω, ticket ω ∂Q) < 1 := by
  obtain ⟨Q, hi, hqp, hpq, hm, he⟩ :=
    ticket_improvable Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl flat_law
  rw [ticket_mean] at he
  exact ⟨Q, hi, hqp, hpq, hm, he, ticket_lt_cover hqp hpq hm⟩

end MathEconLibTest.BoundedReplication
