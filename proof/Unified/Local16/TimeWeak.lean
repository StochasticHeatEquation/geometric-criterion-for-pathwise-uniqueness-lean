import Unified.Local16.TimeInput
import Unified.MildDensity

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Gaussian Unified.Local16.WeakTime Unified.BridgeScale Unified.Tail
variable {φ ψ : Mild.Family} {B : ℝ} {f : Mild.Test}

def testedRate (c : Control a) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (φ ψ : Mild.Family) (ω : Ω) (s : ℝ) :=
  Mild.rate (fun t => X t ω) φ ψ s + ∫ y, c.spatial u (φ s) ω s.toNNReal y

theorem JumpTilt.time_weak [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (hs : LocalSolution D c.γ μ X u)
    (h : Smooth T φ ψ B) :
    let H := testInput c.γ u (Mild.onTime T φ)
    let b := 15 * max 1 (C a)
    ∃ L : ℝ≥0 → Ω → ℝ, Adapted F L ∧ (∀ ω, IsCadlag (fun t => L t ω)) ∧
      Vector.Converges (Q T) T (c.primitives D l u (marked H)) L ∧
      (∀ᵐ ω ∂Q T, IntegrableOn (c.testedRate X u φ ψ ω) (Ioc (0:ℝ) T) volume ∧
        pair (X T ω) (φ T) = pair μ (φ 0) +
          (∫ s in Ioc (0:ℝ) T, c.testedRate X u φ ψ ω s) + L T ω) ∧
      ∀ q : ℝ, 1 ≤ q → q < a.val →
        (∫⁻ ω, (peak (size L) T ω)^q ∂Q T) ≤
          ENNReal.ofReal (stableConst b.toReal a.val q) *
            ∫⁻ ω, (noiseClock a H T ω)^(q/a.val) ∂Q T := by
  intro H b
  have hu := hs.paths.predictable
  have hp := test_pred hu c.γ h.good.1
  obtain ⟨L,ha,hb,ht,hq⟩ := j.noise hs (H := H) hp T (test_clock hs h.good T)
  have hL : Vector.Converges (Q T) T (c.primitives D l u (marked H)) L :=
    fun _ hr => (ht _ hr).1
  obtain ⟨J,hJ,he⟩ := h.original hs
  rw [← test_mark] at hJ
  let R := ContinuousLinearMap.id ℝ ℝ
  have hj := j.coordinate hs (marked_pred (H := H) hp).1 R hJ
    (fun _ => R.le_opNorm _) (fun _ _ _ _ => rfl) (c.test_integrable j.cutoff hu h.good T) hL
  refine ⟨L,ha,hb,hL,?_,hq⟩
  filter_upwards [(j.equivalent T _).mpr he,hj] with ω hw hω
  obtain ⟨hi,hb'⟩ := c.test_bias j.cutoff hu h.good T ω
  have heq : (fun s : ℝ => ∫ y, c.spatial u
      (fun x => Mild.onTime T φ (s.toNNReal,x)) ω s.toNNReal y) =ᵐ[volume.restrict (Ioc (0:ℝ) T)]
      fun s => ∫ y, c.spatial u (φ s) ω s.toNNReal y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
    have hm : s.toNNReal ∈ Ioc 0 T :=
      ⟨Real.toNNReal_pos.mpr hs'.1,Real.toNNReal_le_iff_le_coe.mpr hs'.2⟩
    simp only [Mild.onTime,indicator_of_mem hm,Real.coe_toNNReal _ hs'.1.le]
  have hv := hi.congr heq
  have hv' := hω T le_rfl
  change J T ω = L T ω + c.biasIntegral l u (marked H) T ω at hv'
  rw [integral_congr_ae heq] at hb'
  refine ⟨hw.1.add hv,?_⟩
  unfold testedRate
  rw [integral_add hw.1 hv,hw.2,hv',show c.biasIntegral l u (marked H) T ω = _ from hb']
  ring

end Unified.Local16.Control
