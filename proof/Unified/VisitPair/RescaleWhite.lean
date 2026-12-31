import Unified.VisitPair.RescaleWeak

/- Scale the actual regularized Walsh integral. The factor sqrt 2 is
unchanged in the weak equation. A countable dense set of times suffices
only on the Gaussian side, where these integral versions are continuous. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem TopologicalSpace
open scoped NNReal ENNReal Topology
namespace Unified.VisitPair.Dilation
open Local16 Local17.Zoom
open Local17.Physical (focus powerIndex)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath)
open Gaussian

variable {Ω : Type*} {T : ℝ≥0}

theorem white_test (b : Strong.Fixed 2) (hT : 0 < T) (k γ x : ℝ)
    (v : Paths.Field Ω) (f : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) (z : ℝ) :
    integrand 1 (amplitude (params b hT k x).scheme γ (field T k x v)) (fun p => f p.2)
      t ω z =
    ((T:ℝ)^(-k))^γ * integrand 1 (amplitude b.scheme γ v)
      (fun p => pullTest T x f p.2) (T*t) ω (x+Real.sqrt T*z) := by
  have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)
  simp only [integrand,Real.rpow_one,amplitude_change b hT,pullTest,
    add_sub_cancel_left,inv_mul_cancel_left₀ hs.ne']
  ring

variable [ms : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 ms} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {b : Strong.Fixed 2} {γ : ℝ}
    {μ : State} {X : Paths.Process Ω} {v : Paths.Field Ω}

theorem white_path (hT : 0 < T) (x : ℝ) (p : WhitePath W b.scheme γ μ X v) :
    let k := powerIndex 2 γ
    WhitePath (noise W hT x) (params b hT k x).scheme γ (focus T k x μ)
      (process T k x X) (field T k x v) := by
  intro k
  have path := weak_data hT k x p.data
  refine ⟨p.range,path,?_⟩
  intro f hf
  have ht := isTest hT x hf
  let H := integrand 1 (amplitude b.scheme γ v) (fun q => pullTest T x f q.2)
  let G := integrand 1 (amplitude (params b hT k x).scheme γ (field T k x v))
    (fun q => f q.2)
  have h : PredictableField F H := predictable_integrand
    (amplitude_pred b.scheme γ p.data.predictable) 1
    (ht.1.continuous.measurable.comp measurable_snd)
  have g : PredictableField (changed F hT) G := predictable_integrand
    (amplitude_pred (params b hT k x).scheme γ path.predictable) 1
    (hf.1.continuous.measurable.comp measurable_snd)
  obtain ⟨_,l,a⟩ := p.equation _ ht
  have test := white_test b hT k γ x v f
  have j : LocallySquareIntegrable P G := local_energy hT test l
  have walsh (t : ℝ≥0) : ∀ᵐ ω ∂P, localIntegral (noise W hT x) g j t ω =
      (T:ℝ)^(-k-1/2) * localIntegral W h l (T*t) ω := by
    have r := local_zoom W hT test h l g j t
    rwa [coefficient hT p.range.2 k rfl] at r
  have mf := hf.1.continuous
  have msf := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf.1).2).2.continuous
  refine ⟨mf.integrable_of_hasCompactSupport hf.2,j,?_⟩
  filter_upwards [a,ae_all_iff.mpr fun n => walsh (denseSeq ℝ≥0 n)] with ω hw he
  have eq : ∀ t, localIntegral (noise W hT x) g j t ω =
        (T:ℝ)^(-k-1/2) * localIntegral W h l (T*t) ω :=
    congrFun ((denseRange_denseSeq ℝ≥0).equalizer
      ((localIntegral_spec (noise W hT x) g j).1.1 ω)
      (continuous_const.mul (((localIntegral_spec W h l).1.1 ω).comp
        (continuous_const.mul continuous_id))) (funext he))
  intro t
  obtain ⟨_,_,hi,e⟩ := hw (T*t)
  obtain ⟨ii,ei⟩ := drift_change hT k x (X:=X) (w:=ω) hf t hi
  refine ⟨mf.integrable_of_hasCompactSupport hf.2,
    msf.integrable_of_hasCompactSupport hf.2.deriv.deriv,ii,?_⟩
  rw [ei,eq t,process,pair_change hT k x _ mf,pair_change hT k x _ mf,e]
  ring

end Unified.VisitPair.Dilation
