import Unified.Local16.StrongRestartActual

/-! Fresh ordinary input at a deterministic physical cut. All past
events are covered, with zero probability allowed. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local16.Strong
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.PairFive.Restart
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u v

variable {Ω : Type u} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}
    {E : Type v} [MeasurableSpace E] {ρ : Measure E} {N : Ω → E}

structure Fresh (P : Measure Ω) (G : MeasurableSpace Ω) (N : Ω → E)
    (ρ : Measure E) : Prop where
  meas : Measurable[m] N
  events : ∀ B, MeasurableSet[G] B → ∀ S, MeasurableSet S →
    P (B ∩ (N ⁻¹' S)) = P B * ρ S

/-- The shifted solution comparison supplies the future input law on
every conditioning event, including events with diffuse exit state. -/
theorem of_events {a γ : ℝ} {b : Fixed a} {ξ : Ω → State} {V : Ω → Cad}
    {M : Ω → E} {f : Reader E} {r : ℝ≥0}
    (he : OnEvents P (Shift.filtration (τ := fun _ => r) (at_stop F r)) ξ M V b γ ρ f)
    (hm : Measurable M) (hn : Measurable N) (matchInput : M =ᵐ[P] N) :
    Fresh P (F r) N ρ := by
  refine ⟨hn,?_⟩
  intro B hB S hS
  by_cases hp : P B = 0
  · rw [hp,zero_mul]
    exact measure_mono_null inter_subset_left hp
  have hshift : MeasurableSet[Shift.filtration (τ := fun _ => r) (at_stop F r) 0] B := by
    rw [show Shift.filtration (τ := fun _ => r) (at_stop F r) 0 = F (r+0) from
      Shift.const F r 0,add_zero]
    exact hB
  have h := (he B hshift hp).1
  rw [Shift.conditioned_map _ _ hm] at h
  have err : M =ᵐ[ProbabilityTheory.cond P B] N :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le matchInput
  have mapLaw : (ProbabilityTheory.cond P B).map N = ρ :=
    (Measure.map_congr err).symm.trans h
  have obs := congrArg (fun μ : Measure E => μ S) mapLaw
  change (ProbabilityTheory.cond P B).map N S = ρ S at obs
  rw [Measure.map_apply hn hS] at obs
  rw [← ProbabilityTheory.cond_mul_eq_inter (F.le r _ hB) (N ⁻¹' S) P,obs,mul_comm]

/-- Joint product formula with an arbitrary past variable, under the
unnormalized restriction to any past event. -/
theorem Fresh.joint [IsProbabilityMeasure ρ] (fresh : Fresh P G N ρ)
    (sub : G ≤ m) {S : Type*} [MeasurableSpace S] {ξ : Ω → S} (hξ : Measurable[G] ξ)
    {B : Set Ω} (hB : MeasurableSet[G] B) :
    (P.restrict B).map (fun w => (ξ w,N w)) = ((P.restrict B).map ξ).prod ρ := by
  have mx := hξ.mono sub le_rfl
  symm
  apply Measure.prod_eq
  intro s t hs ht
  rw [Measure.map_apply (mx.prodMk fresh.meas) (hs.prod ht),Measure.map_apply mx hs,
    Measure.restrict_apply' (sub _ hB),Measure.restrict_apply' (sub _ hB)]
  have split : ((fun w => (ξ w,N w)) ⁻¹' (s ×ˢ t)) ∩ B =
      ((ξ ⁻¹' s) ∩ B) ∩ (N ⁻¹' t) := by
    ext w
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  rw [split]
  exact fresh.events _ ((hξ hs).inter hB) _ ht

end SHEUnified.PairFive.Restart
