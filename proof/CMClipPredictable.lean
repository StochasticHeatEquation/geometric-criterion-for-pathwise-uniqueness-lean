import CMShotTail
import CMOrdinaryRead

/-! Predictability on the actual low-mark part of the band. Masking
by the cut event is justified only strictly after the cut. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable {α : Index}
open Unified Unified.Local16 G23.JointLaw
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (N : MarkedPRM α P F) [F.IsComplete P] [F.IsRightContinuous] {h : ℝ≥0}
open SHEClosed.Actual.Tight
open DotCM.Mix (raw4 raw4_meas raw4_ok profile profile_closed fourth cond_sum)

open Unified.Local17 SHEUnified.Group11
open SHEUnified.Group11.Source (Z)
open DotCM.Mix (restore restore_mass restored_raw restore_focus sourceDiagnostics
  read_source outputBound originalZoom originalZoom_time)

open Unified.Local17.Zoom.Jump (markUnit)
variable {γ : ℝ} {b : Strong.Fixed α.val} {ρ : Measure MarkedData} [IsProbabilityMeasure ρ]
    {K : Strong.Laws MarkedData} [IsMarkovKernel K] {r : Strong.Reader MarkedData}
    {w : MarkedData → ℝ} {s : ℝ≥0} {x c : ℝ}

open SHEUnified.Group22.PathReader (leftDensity)
open Unified.Gaussian SheTheorem

theorem clip_pred {f : Ω × Point → ℝ} (hf : MarkedPredictable F f)
    (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) :
    MarkedPredictable F (clip (a:=α) s hh x hc f) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have m₁ : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => (p.1.1,p.2)) :=
    ((Picard.predictable_time (F:=F)).comp measurable_fst).prodMk measurable_snd
  have m₂ : MeasurableSet {p : Point | rank α c (p.2.2 / markUnit α h) < 1/2} :=
    measurableSet_lt ((rank_meas α c).comp (measurable_snd.snd.div_const _)) measurable_const
  exact Measurable.ite (m₁ ((actualBand α s hh x hc).measurable.inter m₂)) hf measurable_const

omit [IsProbabilityMeasure ρ] in
theorem ordinary_clip_pred (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (μ : Strong.State) (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (mw : Measurable[markPast N s] w) (k : ℝ) :
    MarkedPredictable F (clip (a:=α) s hh x hc (ordinaryAt N r μ w h k)) := by
  let X := fun t ω => atState r μ t (fullArray N .all ω)
  let g := fun p : Ω × Point => (h:ℝ)^(-k) * (leftDensity X p.2.1 p.1 p.2.2.1 : ℝ)
  let E := {ω | 0 < w (fullArray N .all ω)}
  have he : MeasurableSet[F s] E :=
    measurableSet_lt measurable_const (mw.comp (mark_known N s))
  have hg : MarkedPredictable F g := by
    have hu : Paths.PredictableField F.predictable (leftDensity X) :=
      (Strong.realize_marked N μ (b:=b) ha hr).data.predictable
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => (p.1,p.2.1)) :=
      measurable_fst.prodMk measurable_snd.fst
    exact (measurable_const (a:=((h:ℝ)^(-k)))).mul
      ((Measurable.comp hu hm).coe_nnreal_real)
  have hpred := (clip_pred (α:=α) hg s hh x hc).futureSet he
  convert hpred using 1
  funext p
  obtain ⟨ω,p⟩ := p
  by_cases ht : s < p.1
  · by_cases hw : 0 < w (fullArray N .all ω) <;>
      simp [futureSet,E,ht,hw,clip,ordinaryAt,g,X]
  · have hn := le_of_not_gt ht
    simp [futureSet,ht,clip_before (a:=α) s hh x hc _ ω p hn]

end DotCM.Gate
#check @DotCM.Gate.clip_pred
#print axioms DotCM.Gate.clip_pred
#check @DotCM.Gate.ordinary_clip_pred
#print axioms DotCM.Gate.ordinary_clip_pred
