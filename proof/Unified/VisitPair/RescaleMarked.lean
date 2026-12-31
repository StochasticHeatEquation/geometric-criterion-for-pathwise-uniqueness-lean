import Unified.VisitPair.RescaleWeak

/- Transport the compensated marked integral on the same space, including
all jump sizes. No continuity at the jumps is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.VisitPair.Dilation
open Local16 Local17.Zoom
open Local17.Physical (focus powerIndex)
open SHEClosed.Actual (amplitude)
open SHEClosed.Actual.Tight.Series (MarkedPath)
open Stable Gaussian

variable {Ω : Type*} {T : ℝ≥0} {a : Stable.Index} {γ : ℝ}

theorem marked_test (a : Stable.Index) (b : Strong.Fixed a.val)
    (hT : 0 < T) (hg : γ < 1) (x : ℝ) (v : Paths.Field Ω) (f : ℝ → ℝ) :
    let k := powerIndex a.val γ
    Jump.back a T x (fun z => markField 1
      (amplitude (params b hT k x).scheme γ (field T k x v)) f z.1 z.2) =
    fun z => (T:ℝ)^(-k-1/2) *
      markField 1 (amplitude b.scheme γ v) (pullTest T x f) z.1 z.2 := by
  intro k
  funext ⟨ω,t,y,r⟩
  have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)
  have hm : max (r/Jump.markUnit a T) 0 =
      (T:ℝ)^(-(3/(2*a.val))) * max r 0 := by
    rw [Jump.mark_factor a hT,mul_max_of_nonneg _ _ (by positivity),mul_zero]
  have hy : f ((y-x)/Real.sqrt T) = pullTest T x f y := by
    rw [pullTest,div_eq_inv_mul]
  have c : ((T:ℝ)^(-k))^γ * (T:ℝ)^(-(3/(2*a.val))) = (T:ℝ)^(-k-1/2) :=
    Jump.multiplier hT a hg
  simp only [Jump.back,Jump.rescale,Prod.map_apply,markField,Real.rpow_one,hy,
    amplitude_change b hT,mul_div_cancel₀ _ hT.ne',mul_div_cancel₀ _ hs.ne',
    add_sub_cancel,hm]
  rw [← c]
  ring

variable [ms : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 ms} [F.IsComplete P] [F.IsRightContinuous]
    {N : MarkedPRM a P F} {b : Strong.Fixed a.val}
    {μ : State} {X : Paths.Process Ω} {v : Paths.Field Ω}

theorem marked_path (hT : 0 < T) (x : ℝ) (p : MarkedPath N b.scheme γ μ X v) :
    let k := powerIndex a.val γ
    MarkedPath (Jump.scaledPRM N hT x) (params b hT k x).scheme γ (focus T k x μ)
      (process T k x X) (field T k x v) := by
  intro k
  refine ⟨p.range,weak_data hT k x p.data,?_⟩
  intro f hf
  obtain ⟨_,I,hI,h⟩ := p.equation _ (isTest hT x hf)
  have j := Jump.integral_change hT (marked_test a b hT p.range.2 x v f) hI
  have mf := hf.1.continuous
  have msf := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf.1).2).2.continuous
  refine ⟨mf.integrable_of_hasCompactSupport hf.2,_,j,?_⟩
  filter_upwards [h] with ω hw
  intro t
  obtain ⟨_,_,hi,e⟩ := hw (T*t)
  obtain ⟨ii,ei⟩ := drift_change hT k x (X:=X) (w:=ω) hf t hi
  refine ⟨mf.integrable_of_hasCompactSupport hf.2,
    msf.integrable_of_hasCompactSupport hf.2.deriv.deriv,ii,?_⟩
  rw [ei,process,pair_change hT k x _ mf,pair_change hT k x _ mf,e]
  dsimp only [k]
  ring

end Unified.VisitPair.Dilation
