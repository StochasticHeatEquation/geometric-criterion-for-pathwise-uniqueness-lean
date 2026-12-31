import Unified.Local16.TiltDamped
import Unified.Local16.WeightedStop

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Conv Volterra SheTheorem

open Unified.BridgeScale Unified.Tail
variable {d : ℝ}

omit m in
theorem weighted_transport (c : Control a) (hd : 4 ≤ d) (hT : (T:ℝ) < 1)
    (u : Paths.Field Ω) (s : ℝ≥0) (ω : Ω) (y : ℝ) :
    c.weightedInput hd hT u s ω y =
      ((Weighted.weight hd hT).comp (transport hT.le c.rate_nn)) (Conv.integrand T c.γ u s ω y) := by
  rw [ContinuousLinearMap.comp_apply,← c.transport_input hT.le u,dampedInput,map_smul]
  rfl

theorem through_weight (hd : 4 ≤ d) (hT : (T:ℝ) < 1) (r : ℝ≥0) (f : Space) :
    through r (Weighted.weight hd hT f) = Weighted.weight hd hT (through r f) := by
  apply Lp.ext
  filter_upwards [through_ae r (Weighted.weight hd hT f),Weighted.weight_ae hd hT (through r f),
    through_ae r f,Weighted.weight_ae hd hT f] with p hp hq hr hf
  rw [hp,hq,hr]
  by_cases h : p.1 ≤ (r:ℝ)
  · simp [h,hf]
  · simp [h]

omit m in
theorem through_weighted (c : Control a) (hd : 4 ≤ d) (hT : (T:ℝ) < 1)
    (u : Paths.Field Ω) {r s : ℝ≥0} (hrs : r ≤ s) (ω : Ω) (y : ℝ) :
    through r (c.weightedInput hd hT u s ω y) = 0 := by
  rw [weightedInput,map_smul,through_weight,Conv.integrand,map_smul,through_atom hrs,
    smul_zero,map_zero,smul_zero]

theorem JumpTilt.weighted_noise [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (hs : LocalSolution D c.γ μ X u)
    (hd : 4 ≤ d) (hT : (T:ℝ) < 1) :
    let H := fun ω s => c.weightedInput hd hT u s ω
    (∀ᵐ ω ∂Q T, noiseClock a H T ω < ∞) ∧
    ∃ M W : ℝ≥0 → Ω → Space,
      Adapted F M ∧ (∀ ω, IsCadlag (fun t => M t ω)) ∧
      Adapted F W ∧ (∀ ω, IsCadlag (fun t => W t ω)) ∧
      Vector.Converges (Q T) T
        (c.primitives D l u (marked (fun ω s => c.dampedInput T u s ω))) M ∧
      Vector.Converges (Q T) T (c.primitives D l u (marked H)) W ∧
      ∀ᵐ ω ∂Q T, c.Damped hT.le μ u ω (M T ω) ∧
        ∀ t ≤ T, W t ω = Weighted.weight hd hT (M t ω) := by
  intro H
  let R := (Weighted.weight hd hT).comp (transport hT.le c.rate_nn)
  have hv := c.weighted_transport hd hT u
  have hf := (stable_clock hs T).mono (fun ω => map_clock_aux a R hv T ω)
  refine ⟨(j.equivalent T _).mpr ?_,?_⟩
  · filter_upwards [hf] with ω hw
    rw [noiseClock_eq]
    exact lt_top_iff_ne_top.mpr hw
  obtain ⟨L,M,_,_,hA,hC,hL,hM,he⟩ := j.damped_mild hs hT.le
  obtain ⟨W,ha,hb,hW,hR⟩ := j.map_noise hs Conv.basis (integrand_pred hs.paths.predictable T c.γ)
    R hv (stable_clock hs T) (c.markBias_integrable j.cutoff hs.paths.predictable T T) hL
  refine ⟨M,W,hA,hC,ha,hb,hM,hW,?_⟩
  filter_upwards [he,hR] with ω hw hω
  refine ⟨hw.2.2,fun t ht => ?_⟩
  rw [hω t ht,hw.2.1 t ht]
  rfl

end Unified.Local16.Control
