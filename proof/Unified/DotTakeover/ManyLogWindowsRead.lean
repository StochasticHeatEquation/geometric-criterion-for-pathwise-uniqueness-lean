import Unified.DotTakeover.SampleUpperLiteralOriginal
import Unified.ManyLog.Windows

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Local16
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.ManyLogProjection
open Unified.ManyLog (Data Windows Pair Sampling)
open Unified.DotTakeover.SampleUpper
open Unified.DotTakeover.Occupation (piMass obs)
open Unified.DotTakeover.EarlyWindow (favorable sampleTimes sampleCenters)
open SHEG14.FirstHit (PaperGrid meshSize)
open Unified.Local16.Window05 (k massPower)
universe w
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
set_option maxHeartbeats 1600000

def grid {α γ : ℝ} (d : Data α γ) (w : Windows) (i : ℕ) : PaperGrid :=
  PaperGrid.mk 0 i w.D.toNNReal d.b

theorem D_large4 (w : Windows) : 4≤w.D.toNNReal := by
  rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ w.D_pos.le]
  norm_num
  linarith [w.D_large,w.H_large]

theorem grid_scalars {α γ : ℝ} (d : Data α γ) (w : Windows) (i : ℕ) :
    let g := grid d w i
    (meshSize i:ℝ)=_root_.Unified.ManyLog.h i ∧
    (g.q:ℝ)=w.u i ∧ g.η=w.η d i ∧
    (g.τ:ℝ)=_root_.Unified.ManyLog.tau (w.u i) ∧
    (g.Δ (massPower α γ):ℝ)=w.Δ d i ∧ g.J (massPower α γ)=w.J d i := by
  intro g
  have hh : (meshSize i:ℝ)=_root_.Unified.ManyLog.h i := by simp [meshSize,_root_.Unified.ManyLog.h]
  have hq : (g.q:ℝ)=w.u i := by
    simp [g,grid,PaperGrid.q,SHEG14.FirstHit.samplingUnit,hh,Windows.u,_root_.Unified.ManyLog.unitTime,Real.coe_toNNReal _ w.D_pos.le]
  have hη : g.η=w.η d i := by
    unfold PaperGrid.η SHEG14.FirstHit.samplingEta Windows.η _root_.Unified.ManyLog.eta
    change (g.q:ℝ)^d.b=(w.u i)^d.b
    rw [hq]
  have hτ : (g.τ:ℝ)=_root_.Unified.ManyLog.tau (w.u i) := by
    rw [PaperGrid.τ,SHEG14.FirstHit.samplingTau_eq,hq]
    rfl
  have ha : massPower α γ = _root_.Unified.ManyLog.exponentA α γ := rfl
  have hΔ : (g.Δ (massPower α γ):ℝ)=w.Δ d i := by
    rw [Unified.DotTakeover.SampleUpper.paper_delta_eq g (D_large4 w) _,hq,ha]
    rfl
  refine ⟨hh,hq,hη,hτ,hΔ,?_⟩
  change ⌊(g.τ:ℝ)/(g.Δ (massPower α γ):ℝ)⌋₊ = _
  rw [hτ,hΔ]
  rfl

theorem ball_reader (μ : FiniteMeasure ℝ) (x r : ℝ) :
    _root_.Unified.ManyLog.ball μ x r = obs μ (Metric.ball x r) := by
  rw [_root_.Unified.ManyLog.ball,obs,Real.ball_eq_Ioo]

theorem heat_reader (μ : FiniteMeasure ℝ) (h x : ℝ) :
    _root_.Unified.ManyLog.heat μ h x = HeatStart.evolve μ h x := rfl

theorem pi_reader_value {α γ : ℝ} (p : Pair.{w} α γ) (t x r : ℝ) (ω : p.Ω)
    (ho : (p.Y t.toNNReal ω).toMeasure ≤ (p.X t.toNNReal ω).toMeasure) :
    p.piBall t x r ω = (piMass p.X p.Y t.toNNReal (Metric.ball x r) ω).toReal := by
  have hn : 0≤massDifference p.X p.Y ω t.toNNReal := by
    have h := Unified.DotTakeover.Occupation.obs_mono (p.X t.toNNReal ω) (p.Y t.toNNReal ω) ho univ
    simpa [obs,Measure.real,← FiniteMeasure.ennreal_mass,massDifference,sub_nonneg] using h
  have ht : (gapState p.X p.Y t.toNNReal ω).toMeasure univ =
      ENNReal.ofReal (massDifference p.X p.Y ω t.toNNReal) := gap_total _ _ ho
  unfold _root_.Unified.ManyLog.Pair.piBall _root_.Unified.ManyLog.Ordinary.gap
  rw [ball_reader]
  unfold piMass obs _root_.Unified.ManyLog.Pair.M
  rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ht,ENNReal.toReal_ofReal hn]
  rw [div_eq_mul_inv,mul_comm]
  rfl

theorem same_time {α γ : ℝ} (d : Data α γ) (w : Windows) (i l : ℕ) (t : ℝ)
    (ht : t∈sampleTimes) (hl : l<w.J d i) :
    (w.time d i l t).toNNReal =
      Unified.DotTakeover.Occupation.sampleTime
        (v0 (_root_.Unified.ManyLog.h i) (w.u i) t)
        ((grid d w i).Δ (massPower α γ)) l := by
  obtain ⟨_,_,_,_,hd, _⟩ := grid_scalars d w i
  have hx := w.ordered_times d i l hl (show t∈Icc (5/4:ℝ) (3/2) from ht)
  have hv : 0≤w.time d i l t := by linarith [hx.1,hx.2.1,hx.2.2.1]
  have hv0 : 0≤t-_root_.Unified.ManyLog.h i+2*w.u i := by
    have h0 := hx.1
    unfold Windows.s₀ at h0
    linarith [w.u_pos i]
  apply NNReal.coe_injective
  rw [Real.coe_toNNReal _ hv]
  unfold Unified.DotTakeover.Occupation.sampleTime v0
  push_cast
  rw [Real.coe_toNNReal _ hv0,hd]
  unfold Windows.time Windows.s₁ Windows.s₀
  ring

theorem same_events {α γ : ℝ} (d : Data α γ) (w : Windows) (p : Pair.{w} α γ)
    (i l : ℕ) (t x : ℝ) (ht : t∈sampleTimes) (hl : l<w.J d i) :
    w.E p i t x = earlySet p.Y (_root_.Unified.ManyLog.h i) (w.u i) (k α γ)
        w.H w.c₀ w.C₀ t x ∧
    w.G d p i l t x = goodSet p.Y (_root_.Unified.ManyLog.h i) (w.u i) (k α γ)
        d.b w.C₁ w.R ((grid d w i).Δ (massPower α γ)) t x l := by
  have heq : (w.s₁ i t).toNNReal = s1 (_root_.Unified.ManyLog.h i) (w.u i) t := rfl
  have hm : w.massUnit α γ i = (w.u i)^(k α γ+1/2) := rfl
  have hη : w.η d i = (w.u i)^d.b := rfl
  have hv := same_time d w i l t ht hl
  constructor
  · ext ω
    simp only [Windows.E,_root_.Unified.ManyLog.Ordinary.lowerAt,mem_setOf_eq,heq,heat_reader,ball_reader,
      hm,Windows.r,earlySet,favorable,obs]
    rfl
  · ext ω
    simp only [Windows.G,_root_.Unified.ManyLog.Ordinary.lowerAt,mem_setOf_eq,hv,heat_reader,ball_reader,
      hη,Windows.r,goodSet]
    rfl

theorem same_observation_ae {α γ : ℝ} (d : Data α γ) (w : Windows)
    (p : Pair.{w} α γ) (i l : ℕ) (t x : ℝ) (ht : t∈sampleTimes) (hl : l<w.J d i) :
    (fun ω=>w.S d p i l t x ω) =ᵐ[p.Q]
      fun ω=>observation p.X p.Y (_root_.Unified.ManyLog.h i) (w.u i) (k α γ)
        d.b w.H w.c₀ w.C₀ w.C₁ w.R ((grid d w i).Δ (massPower α γ)) t x l ω := by
  have hQP : p.Q≪p.P := withDensity_absolutelyContinuous _ _
  have ho := (_root_.Unified.ManyLog.Ordinary.strong_order p.coef d.admissible p.upper p.lower).filter_mono hQP.ae_le
  obtain ⟨he,hg⟩ := same_events d w p i l t x ht hl
  have htime := same_time d w i l t ht hl
  filter_upwards [ho] with ω hω
  unfold Windows.S observation
  rw [he,hg]
  by_cases hmem : ω∈earlySet p.Y (_root_.Unified.ManyLog.h i) (w.u i) (k α γ)
        w.H w.c₀ w.C₀ t x ∩ goodSet p.Y (_root_.Unified.ManyLog.h i) (w.u i) (k α γ)
        d.b w.C₁ w.R ((grid d w i).Δ (massPower α γ)) t x l
  · rw [indicator_of_mem hmem,indicator_of_mem hmem,pi_reader_value p _ _ _ ω (hω _),htime]
    rfl
  · rw [indicator_of_notMem hmem,indicator_of_notMem hmem]

end Unified.DotTakeover.ManyLogProjection
#print axioms Unified.DotTakeover.ManyLogProjection.grid_scalars
#print axioms Unified.DotTakeover.ManyLogProjection.pi_reader_value
#print axioms Unified.DotTakeover.ManyLogProjection.same_time
#print axioms Unified.DotTakeover.ManyLogProjection.same_events
#print axioms Unified.DotTakeover.ManyLogProjection.same_observation_ae

