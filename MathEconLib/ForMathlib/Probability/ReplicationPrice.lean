/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.ForMathlib.Probability.BoundedReplication
public import MathEconLib.ForMathlib.Probability.ContinuousMartingaleLaw
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Linarith

/-!
# Exact replication and the second fundamental theorem

A bounded claim whose upper price is attained under an equivalent local
martingale law has an exact hedge with a uniform wealth bound. In particular,
a single claim is replicable at a given cost iff all equivalent valuations
agree with that cost. The second theorem follows by applying this to indicators.

The portfolios converge uniformly along almost every path. This is stronger
than a statement about terminal approximation in the mean of an individual law.
-/

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace ProbabilityTheory

variable {Ω I J : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrderBot I]
    [OrderTop I] [TopologicalSpace I] {𝓕 : Filtration I m} {S : J → I → Ω → ℝ}
    {P Q : Measure Ω} {G : Submodule ℝ (I → Ω → ℝ)}

/-- Every law annihilating the elementary gains also gives mean zero to any
exact hedge obtained with a common absolute wealth bound. -/
public theorem BoundedReplication.integral_eq_zero [IsProbabilityMeasure Q]
    {g : Ω → ℝ} (h : BoundedReplication 𝓕 P G g) (hg : IsStableProcessSpace 𝓕 G)
    (hqp : Q ≪ P) (hQ : ∀ x ∈ terminalSpace P G, ∫ ω, x ω ∂Q = 0) :
    ∫ ω, g ω ∂Q = 0 := by
  obtain ⟨Z, a, hz, hb, _, _, hl⟩ := h
  have ht : ∀ᵐ ω ∂Q, Tendsto (fun n ↦ Z n ⊤ ω) atTop (𝓝 (g ω)) := by
    filter_upwards [hqp.ae_le hl] with ω ⟨y, hy, he⟩
    rw [← he]
    exact hy.tendsto_at ⊤
  have hs := tendsto_integral_of_dominated_convergence (F := fun n ↦ Z n ⊤)
    (fun _ ↦ a) (fun n ↦ (hg.measurable (hz n) ⊤).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ ae_of_all _ (hb n ⊤)) ht
  exact tendsto_nhds_unique hs (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n ↦ (hg.integral_terminal_eq_zero hqp hQ (hz n)).symm))

private lemma net_integral [IsProbabilityMeasure Q] (hqp : Q ≪ P) (f : Lp ℝ ∞ P) (a : ℝ) :
    Integrable (fun ω ↦ f ω - a) Q ∧
    (∫ ω, f ω - a ∂Q) = (∫ ω, f ω ∂Q) - a := by
  have hi : Integrable f Q := by
    refine Integrable.of_bound (Lp.stronglyMeasurable f).aestronglyMeasurable ‖f‖ (hqp.ae_le ?_)
    change ∀ᵐ ω ∂P, ‖f ω‖ ≤ ‖f‖
    simpa only [Lp.norm_def, toReal_eLpNorm] using ae_le_lpNorm_exponent_top (Lp.memLp f)
  exact ⟨hi.sub (integrable_const a), by rw [integral_sub hi (integrable_const _), integral_const,
    probReal_univ, one_smul]⟩

variable [OrderTopology I] [SecondCountableTopology I] [DenselyOrdered I]
    [IsProbabilityMeasure P]

/-- If a single equivalent local martingale law attains an upper bound on all
valuations, a bounded hedge delivers the claim at that price. -/
public theorem boundedReplication_of_maximal_valuation [IsProbabilityMeasure Q]
    (ha : ∀ j, StronglyAdapted 𝓕 (S j))
    (hc : ∀ j ω, Continuous (fun t ↦ S j t ω))
    (hqp : Q ≪ P) (hpq : P ≪ Q) (hQ : ∀ j, Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 (S j) Q)
    (f : Lp ℝ ∞ P) (a : ℝ) (he : (∫ ω, f ω ∂Q) = a)
    (hu : ∀ R : Measure Ω, IsProbabilityMeasure R → R ≪ P → P ≪ R →
      (∀ j, Locally (fun Y ↦ Martingale Y 𝓕 R) 𝓕 (S j) R) → (∫ ω, f ω ∂R) ≤ a) :
    BoundedReplication 𝓕 P (localizedGains 𝓕 S) (fun ω ↦ f ω - a) := by
  have hn := (exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk ha hc).mp
    ⟨Q, inferInstance, hqp, hpq, hQ⟩
  have hg := isStableProcessSpace_localizedGains ha hc
  obtain ⟨hi, hint⟩ := net_integral hqp f a
  refine hg.boundedReplication_of_covered hn hqp hpq
    ((integral_zero_localizedGains_iff hqp ha hc).mpr hQ) hi
    (hint.trans (sub_eq_zero.mpr he))
    (show 0 < ‖f‖ + |a| + 1 by positivity) ?_ ?_
  · have hb : ∀ᵐ ω ∂P, ‖f ω‖ ≤ ‖f‖ := by
      simpa only [Lp.norm_def, toReal_eLpNorm] using ae_le_lpNorm_exponent_top (Lp.memLp f)
    filter_upwards [hb] with ω hω
    linarith only [neg_le_abs a, (le_abs_self (f ω)).trans hω]
  · have hx := (covered_sub_const_iff_forall_local_martingales ha hc hn f a).mpr hu
    obtain ⟨Z, b, hz, hb, hcy, hct, ht⟩ := hx
    refine ⟨Z, b, hz, hb, hcy, hct, ?_⟩
    filter_upwards [ht, Lp.coeFn_sub f (Lp.const ∞ P a), Lp.coeFn_const ∞ P a] with ω hw h₁ h₂
    simpa only [h₁, Pi.sub_apply, h₂, Function.const_apply] using hw

/-- A bounded claim is exactly replicable at cost `a` if and only if all
equivalent local martingale probabilities assign it that value. -/
public theorem boundedReplication_iff_forall_local_martingales
    (ha : ∀ j, StronglyAdapted 𝓕 (S j))
    (hc : ∀ j ω, Continuous (fun t ↦ S j t ω))
    (hn : NoFreeLunchVanishingRisk 𝓕 P (localizedGains 𝓕 S)) (f : Lp ℝ ∞ P) (a : ℝ) :
    BoundedReplication 𝓕 P (localizedGains 𝓕 S) (fun ω ↦ f ω - a) ↔
    ∀ Q : Measure Ω, IsProbabilityMeasure Q → Q ≪ P → P ≪ Q →
      (∀ j, Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 (S j) Q) → (∫ ω, f ω ∂Q) = a := by
  constructor
  · intro h Q _ hqp _ hQ
    have he := h.integral_eq_zero (isStableProcessSpace_localizedGains ha hc) hqp
      ((integral_zero_localizedGains_iff hqp ha hc).mpr hQ)
    rw [(net_integral hqp f a).2, sub_eq_zero] at he
    exact he
  · intro h
    obtain ⟨Q, hQ, hqp, hpq, hs⟩ :=
      (exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk ha hc).mpr hn
    exact boundedReplication_of_maximal_valuation ha hc hqp hpq hs f a (h Q hQ hqp hpq hs)
      (fun R hR hrp hpr hr ↦ (h R hR hrp hpr hr).le)

private lemma eq_of_bounded_integrals {R : Measure Ω} [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] (hqp : Q ≪ P) (hrp : R ≪ P)
    (h : ∀ f : Lp ℝ ∞ P, (∫ ω, f ω ∂Q) = ∫ ω, f ω ∂R) : Q = R := by
  refine Measure.ext fun A hA ↦ (ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top Q A) (measure_ne_top R A)).mp ?_
  let f := indicatorConstLp ∞ hA (measure_ne_top P A) (1 : ℝ)
  have he : f =ᵐ[P] A.indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
  have H := h f
  rw [integral_congr_ae (hqp.ae_le he), integral_congr_ae (hrp.ae_le he),
    integral_indicator hA, integral_indicator hA, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one] at H
  exact H

/-- **Second FTAP with exact replication.** On a compact continuous time
interval, a unique equivalent local martingale law is equivalent to vanishing-risk
no free lunch and exact bounded replication of every bounded claim. -/
public theorem existsUnique_equivalent_local_martingale_iff_boundedReplication
    (ha : ∀ j, StronglyAdapted 𝓕 (S j))
    (hc : ∀ j ω, Continuous (fun t ↦ S j t ω)) :
    (∃! Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ j, Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 (S j) Q) ↔
    NoFreeLunchVanishingRisk 𝓕 P (localizedGains 𝓕 S) ∧
    ∀ f : Lp ℝ ∞ P, ∃ a : ℝ,
      BoundedReplication 𝓕 P (localizedGains 𝓕 S) (fun ω ↦ f ω - a) := by
  constructor
  · rintro ⟨Q, hQ, hu⟩
    have hn := (exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk ha hc).mp
      ⟨Q, hQ⟩
    refine ⟨hn, fun f ↦ ⟨∫ ω, f ω ∂Q,
      (boundedReplication_iff_forall_local_martingales ha hc hn _ _).mpr ?_⟩⟩
    intro R hR hrp hpr hm
    rw [hu R ⟨hR, hrp, hpr, hm⟩]
  · rintro ⟨hn, hr⟩
    obtain ⟨Q, hQ, hqp, hpq, hs⟩ :=
      (exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk ha hc).mpr hn
    refine ⟨Q, ⟨hQ, hqp, hpq, hs⟩, ?_⟩
    rintro R ⟨hR, hrp, hpr, hm⟩
    apply eq_of_bounded_integrals hrp hqp
    intro f
    obtain ⟨a, he⟩ := hr f
    have hu := (boundedReplication_iff_forall_local_martingales ha hc hn _ _).mp he
    exact (hu R hR hrp hpr hm).trans (hu Q hQ hqp hpq hs).symm

end ProbabilityTheory
