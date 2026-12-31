import MSGOriginal
import Unified.DotTakeover.SampleUpperRead

/- The two sides read the same paths and use the exact same sets.
   Only the notation for the normalized mass requires an a.e. identity. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples.SameEvent
open Local16 VisitPair
open Local17.Physical (powerIndex)
open DotTakeover.Occupation (piMass sampleTime)
open DotTakeover.SampleUpper (earlySet goodSet observation v0)
open ManyLog (Data Windows h exponentA)
open SHEG14.FirstHit (PaperGrid meshSize samplingUnit samplingTau_eq samplingDelta samplingEta samplingCount)
universe w
variable {α γ : ℝ}
variable (d : ManyLog.Data α γ) (W : ManyLog.Windows) (p : ManyLog.Pair.{w} α γ)
    (i l : ℕ) (t x : ℝ)

def grid : PaperGrid := ⟨0,i,W.D.toNNReal,d.b⟩

theorem mesh : (meshSize i:ℝ) = h i := by
  unfold meshSize h
  push_cast
  rfl

theorem unit : ((grid d W i).q:ℝ) = W.u i := by
  change (samplingUnit i W.D.toNNReal:ℝ) = W.u i
  rw [samplingUnit,NNReal.coe_div,mesh,Real.coe_toNNReal _ W.D_pos.le]
  rfl

theorem step : (grid d W i).Δ (exponentA α γ) = (W.Δ d i).toNNReal := by
  unfold PaperGrid.Δ samplingDelta samplingEta
  rw [unit]
  rfl

theorem count : (grid d W i).J (exponentA α γ) = W.J d i := by
  change ⌊(SHEG14.FirstHit.samplingTau (grid d W i).q:ℝ) /
    ((grid d W i).Δ (exponentA α γ):ℝ)⌋₊ = _
  rw [samplingTau_eq,step,unit,Real.coe_toNNReal _ (W.step_positive d i).le]
  rfl

theorem time (ht : t ∈ Icc (5/4:ℝ) (3/2)) :
    sampleTime (v0 (h i) (W.u i) t) (W.Δ d i).toNNReal l =
      (W.time d i l t).toNNReal := by
  have hh : h i ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hv : 0 ≤ t-h i+2*W.u i := by linarith [W.u_pos i,ht.1]
  have he : W.time d i l t = t-h i+2*W.u i+(l:ℝ)*W.Δ d i := by
    unfold Windows.time Windows.s₁ Windows.s₀
    ring
  rw [he]
  apply NNReal.eq
  have hΔ := W.step_positive d i
  rw [sampleTime,v0,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_natCast,Real.coe_toNNReal _ hv,
    Real.coe_toNNReal _ hΔ.le,Real.coe_toNNReal _ (add_nonneg hv (by positivity))]

theorem early :
    earlySet p.Y (h i) (W.u i) (powerIndex α γ) W.H W.c₀ W.C₀ t x = W.E p i t x := by
  unfold earlySet DotTakeover.EarlyWindow.favorable
  rw [Real.ball_eq_Ioo]
  rfl

theorem good (ht : t ∈ Icc (5/4:ℝ) (3/2)) :
    goodSet p.Y (h i) (W.u i) (powerIndex α γ) d.b W.C₁ W.R
      (W.Δ d i).toNNReal t x l = W.G d p i l t x := by
  unfold goodSet
  rw [time d W i l t ht,Real.ball_eq_Ioo]
  rfl

include d in
theorem mass_identity :
    ∀ᵐ ω ∂p.Q, ∀ s x r : ℝ, (piMass p.X p.Y s.toNNReal (Metric.ball x r) ω).toReal =
      p.piBall s x r ω := by
  have ac : p.Q ≪ p.P := withDensity_absolutelyContinuous _ _
  filter_upwards [(p.order_all d.admissible).filter_mono ac.ae_le] with ω ho s x r
  rw [Real.ball_eq_Ioo]
  have hm : (p.gap s ω).toMeasure.real univ = p.M s.toNNReal ω :=
    (diff_eq (ho s.toNNReal) univ).symm
  unfold piMass ManyLog.Pair.piBall
  dsimp only
  rw [ENNReal.toReal_mul,ENNReal.toReal_inv,inv_mul_eq_div,← hm]
  rfl

theorem observation_eq (ht : t ∈ Icc (5/4:ℝ) (3/2)) :
    observation p.X p.Y (h i) (W.u i) (powerIndex α γ) d.b W.H W.c₀ W.C₀ W.C₁ W.R
      (W.Δ d i).toNNReal t x l =ᵐ[p.Q] W.S d p i l t x := by
  filter_upwards [mass_identity d p] with ω hw
  unfold observation Windows.S
  rw [early,good d W p i l t x ht,time d W i l t ht]
  by_cases hω : ω ∈ W.E p i t x ∩ W.G d p i l t x
  · rw [indicator_of_mem hω,indicator_of_mem hω]
    exact hw _ _ _
  rw [indicator_of_notMem hω,indicator_of_notMem hω]

end Unified.ManySamples.SameEvent
