/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.ForMathlib.Probability.ReplicationPrice
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A common value process for all pricing laws

A uniformly bounded sequence of hedges determines one adapted process, before
choosing a probability for valuation. Its paths are continuous almost surely.
If the elementary gains have mean zero, the process is a martingale. Hence its
value at any intermediate date is the conditional value of its terminal payoff
under every equivalent local martingale probability.
-/

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace ProbabilityTheory

variable {Ω I J : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrderBot I]
    [OrderTop I] [TopologicalSpace I] {𝓕 : Filtration I m}
    {P Q : Measure Ω} {G : Submodule ℝ (I → Ω → ℝ)}

/-- Every elementary portfolio is a martingale under a law annihilating the
terminal space. Test by buying on an event between two dates. -/
public lemma IsStableProcessSpace.martingale_of_integral_eq_zero [IsProbabilityMeasure Q]
    (hg : IsStableProcessSpace 𝓕 G) (hqp : Q ≪ P)
    (hQ : ∀ x ∈ terminalSpace P G, ∫ ω, x ω ∂Q = 0)
    {Y : I → Ω → ℝ} (hy : Y ∈ G) : Martingale Y 𝓕 Q := by
  obtain ⟨C, hC⟩ := hg.bound _ hy
  have hi (t : I) : Integrable (Y t) Q :=
    Integrable.of_bound (hg.measurable hy t).aestronglyMeasurable C (ae_of_all _ (hC t))
  refine ⟨hg.adapted _ hy, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hi t)
    (fun _ _ _ ↦ (hi s).integrableOn) ?_ (hg.adapted _ hy s).aestronglyMeasurable).symm
  intro A hA _
  let H := A.indicator (fun _ ↦ (1 : ℝ))
  have hm : Measurable[𝓕 s] H := measurable_const.indicator hA
  have hb : ∃ C, ∀ ω, ‖H ω‖ ≤ C := by
    refine ⟨1, fun ω ↦ ?_⟩
    by_cases h : ω ∈ A <;> simp [H, h]
  have he := hg.integral_terminal_eq_zero hqp hQ (hg.step hy hst hm hb)
  have hi' : (fun ω ↦ H ω * (Y (min ⊤ t) ω - Y (min ⊤ s) ω)) =
      A.indicator (fun ω ↦ Y t ω - Y s ω) := by
    ext ω
    by_cases h : ω ∈ A <;> simp [H, h]
  rw [hi', integral_indicator (𝓕.le s _ hA), integral_sub (hi t).integrableOn
    (hi s).integrableOn, sub_eq_zero] at he
  exact he.symm

/-- An exact bounded hedge produces one price process, continuous almost surely
under the reference probability and a martingale under all absolutely continuous
probabilities pricing the terminal space at zero. -/
public theorem BoundedReplication.exists_martingale
    {g : Ω → ℝ} (h : BoundedReplication 𝓕 P G g) (hg : IsStableProcessSpace 𝓕 G) :
    ∃ X : I → Ω → ℝ, StronglyAdapted 𝓕 X ∧ X ⊥ = 0 ∧ X ⊤ =ᵐ[P] g ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
      ∀ Q : Measure Ω, IsProbabilityMeasure Q → Q ≪ P →
        (∀ x ∈ terminalSpace P G, ∫ ω, x ω ∂Q = 0) → Martingale X 𝓕 Q := by
  obtain ⟨Z, C, hz, hb, _, _, hl⟩ := h
  let X (t : I) (ω : Ω) := limUnder atTop (fun n ↦ Z n t ω)
  have ha : StronglyAdapted 𝓕 X := by
    intro t
    let : MeasurableSpace Ω := 𝓕 t
    exact StronglyMeasurable.limUnder (f := fun n ↦ Z n t)
      (fun n ↦ hg.adapted _ (hz n) t)
  have hlim : ∀ᵐ ω ∂P,
      TendstoUniformly (fun n t ↦ Z n t ω) (fun t ↦ X t ω) atTop ∧ X ⊤ ω = g ω := by
    filter_upwards [hl] with ω ⟨y, hy, he⟩
    have hx : (fun t ↦ X t ω) = y := funext fun t ↦ (hy.tendsto_at t).limUnder_eq
    exact ⟨hx.symm ▸ hy, (congrFun hx ⊤).trans he⟩
  refine ⟨X, ha, ?_, hlim.mono (fun _ hω ↦ hω.2), ?_, ?_⟩
  · ext ω
    exact (show Tendsto (fun n ↦ Z n ⊥ ω) atTop (𝓝 0) by
      simpa only [fun n ↦ hg.start _ (hz n) ω] using
        (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))).limUnder_eq
  · filter_upwards [hlim] with ω hω
    exact hω.1.continuous (Eventually.of_forall fun n ↦ hg.continuous _ (hz n) ω).frequently
  intro Q _ hqp hQ
  have ht (t) : ∀ᵐ ω ∂Q, Tendsto (fun n ↦ Z n t ω) atTop (𝓝 (X t ω)) :=
    hqp.ae_le (hlim.mono fun ω hω ↦ hω.1.tendsto_at t)
  have hi (t : I) : Integrable (X t) Q := by
    refine Integrable.of_bound ((ha t).mono (𝓕.le t)).aestronglyMeasurable C ?_
    filter_upwards [ht t] with ω hω
    exact le_of_tendsto hω.norm (Eventually.of_forall fun n ↦ hb n t ω)
  have hst (A : Set Ω) (t : I) : Tendsto (fun n ↦ ∫ ω in A, Z n t ω ∂Q) atTop
      (𝓝 (∫ ω in A, X t ω ∂Q)) :=
    tendsto_integral_of_dominated_convergence (F := fun n ↦ Z n t) (fun _ ↦ C)
      (fun n ↦ (hg.measurable (hz n) t).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ ae_of_all _ (hb n t)) (ae_restrict_of_ae (ht t))
  refine ⟨ha, fun s t hle ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hi t)
    (fun _ _ _ ↦ (hi s).integrableOn) ?_ (ha s).aestronglyMeasurable).symm
  intro A hA _
  exact tendsto_nhds_unique ((hst A s).congr' (Eventually.of_forall fun n ↦
    (hg.martingale_of_integral_eq_zero hqp hQ (hz n)).setIntegral_eq hle hA)) (hst A t)

variable [OrderTopology I] [SecondCountableTopology I] [DenselyOrdered I]
    {S : J → I → Ω → ℝ}

/-- A single adapted version of the conditional expected net payoff, simultaneously
under every equivalent local martingale law and at every intermediate date. -/
public theorem BoundedReplication.exists_condExp_version
    (ha : ∀ j, StronglyAdapted 𝓕 (S j))
    (hc : ∀ j ω, Continuous (fun t ↦ S j t ω)) {g : Ω → ℝ}
    (h : BoundedReplication 𝓕 P (localizedGains 𝓕 S) g) :
    ∃ X : I → Ω → ℝ, StronglyAdapted 𝓕 X ∧ X ⊥ = 0 ∧ X ⊤ =ᵐ[P] g ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
      ∀ Q : Measure Ω, IsProbabilityMeasure Q → Q ≪ P →
        (∀ j, Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 (S j) Q) →
        ∀ t, Q[g | 𝓕 t] =ᵐ[Q] X t := by
  obtain ⟨X, had, h₀, h₁, hpath, hm⟩ := h.exists_martingale
    (isStableProcessSpace_localizedGains ha hc)
  refine ⟨X, had, h₀, h₁, hpath, fun Q hi hqp hs t ↦ ?_⟩
  exact (condExp_congr_ae (hqp.ae_eq h₁).symm).trans
    ((hm Q hi hqp ((integral_zero_localizedGains_iff hqp ha hc).mpr hs)).2 t ⊤ le_top)

end ProbabilityTheory
