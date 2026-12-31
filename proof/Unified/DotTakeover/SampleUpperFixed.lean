import Unified.DotTakeover.SampleUpperFirstShort
import Unified.DotTakeover.SampleUpperGridRatio
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.SampleUpper
open Unified.DotTakeover.Occupation
open Unified.DotTakeover.EarlyWindow (sampleTimes sampleCenters)
open Strong (Fixed)
open G23.JointLaw (Joint WhiteData MarkedData WhiteLaw MarkedLaw)
open Unified.Local16.Window05 (k massPower)
open SHEG14.FirstHit (PaperGrid meshSize meshSize_le_one samplingUnit samplingUnit_pos samplingUnit_le_one samplingCount_mul_le
  hitWeight sampleW oscLog testOne outerBall badMassError badMassEvent sampling_bias_data sampling_ratio_martingale)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard
set_option maxHeartbeats 1000000

def paperReadSum {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (X Y : Paths.Process Ω)
    (g : PaperGrid) (α γ H0 c0 C0 C1 R : ℝ) :=
  readSum Q X Y (meshSize g.i) g.q (k α γ) g.bStar H0 c0 C0 C1 R (g.Δ (massPower α γ)) (g.J (massPower α γ))

def paperReadEarly {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (Y : Paths.Process Ω)
    (g : PaperGrid) (α γ H0 c0 C0 : ℝ) :=
  readEarly Q Y (meshSize g.i) g.q (k α γ) H0 c0 C0

theorem fixed_ordinary_sample_bracket {α γ : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {L : ClockRoot.Driver P F α} {B : Fixed α} {X Y : Paths.Process Ω}
    {ux uy : Paths.Field Ω} {μ ν : FM}
    (hg : RootAux.Admissible α γ)
    (hX : SchemePath L B.scheme γ μ X ux) (hY : SchemePath L B.scheme γ ν Y uy)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure)
    {m0 : ℝ} (hm0 : 0<m0) (hmass : (μ.mass:ℝ)-(ν.mass:ℝ)=m0)
    (K : ℝ≥0 → Unified.Laplace30.Terminal) (hK : Unified.Hit27.Realized L B γ K)
    (g : PaperGrid) (hi : 2≤g.i) (hD0 : 4≤g.D0) (hJ : 0<g.J (massPower α γ)) (hb : 0<g.bStar)
    (H0 c0 C0 C1 R A C M e errHit OBound : ℝ)
    (hH0 : 1≤H0) (hC1 : 0≤C1) (hR : 8≤R) (hA : 0≤A) (hC : 0≤C) (hM : 0<M)
    (he : 0≤e) (hHitErr : 0≤errHit) (hOB : 0≤OBound)
    (hShort : ∀ x : ℝ, |x|≤2 → ∀ j : ℕ, 0<j → j≤g.J (massPower α γ) →
      Unified.Hit27.ShortError (K ((j:ℝ≥0)*g.Δ (massPower α γ))) (innerTest x R g.q g.bStar)
        ((j:ℝ)*(g.Δ (massPower α γ):ℝ)) (massPower α γ) C e)
    (hHit : ∀ t : ℝ≥0, 5/4≤t → t≤3/2 → ∀ x : ℝ, |x|≤2 →
      let gp : PaperGrid := {g with t:=t}
      let Q := Bias.law P (ratio X Y m0) 2
      (∫⁻ w, hitWeight (gp.H α γ X Y x R H0 c0 C0 C1 A) (sampleW X Y (gp.v (massPower α γ)) x R gp.q) w ∂Q) ≤
        4*(∫⁻ w in oscLog (ratio X Y m0) (gp.s1+gp.q) gp.T,
          normalized X Y gp.T (testOne (outerBall x R gp.q)) w ∂Q)+ENNReal.ofReal errHit)
    (hOsc : DotBias6.oscAverage (Bias.law P (ratio X Y m0) 2) (ratio X Y m0)
      (-(meshSize g.i:ℝ)+2*(g.q:ℝ)) (2*tau g.q) ≤ ENNReal.ofReal OBound) :
    let Q := Bias.law P (ratio X Y m0) 2
    let u := (g.q:ℝ)
    let a := massPower α γ
    let η := u^g.bStar
    let J := g.J a
    bracket (paperReadSum Q X Y g α γ H0 c0 C0 C1 R) ≤
      (1+Real.exp (C1+1)*C)*(1+Real.log J)*
        (A*η*(tau u)^(-a)*bracket (paperReadEarly Q Y g α γ H0 c0 C0)+
          4*(2*(3*R*Real.sqrt u/4))*OBound+errHit)+
      2*(Real.exp (C1+1)*tailConstant (admissible_massPower_ge_one hg) hb.le hM*u^M+
         (J:ℝ)^2*(Real.exp (C1+1)*η*e*m0⁻¹+badMassError P X Y m0 η)) := by
  intro Q u a η J
  have ha : 1≤a := admissible_massPower_ge_one hg
  have hu : 0<u := NNReal.coe_pos.mpr (samplingUnit_pos g.i hD0)
  have hh := paper_mesh_small g hi
  have h4 := paper_four_q g hD0
  have hΔ : (g.Δ a:ℝ)=η^(1/a) := paper_delta_eq g hD0 a
  have hD : (J:ℝ)*(g.Δ a:ℝ) ≤ tau u := by
    have h := NNReal.coe_le_coe.mpr (samplingCount_mul_le (samplingUnit_pos g.i hD0) g.bStar a)
    rw [← show (g.τ:ℝ)=tau u from SHEG14.FirstHit.samplingTau_eq g.q]
    exact_mod_cast h
  have hCut : 0≤A*η*(tau u)^(-a) := mul_nonneg (mul_nonneg hA (Real.rpow_nonneg hu.le _)) (Real.rpow_nonneg (tau_pos hu).le _)
  have hm := sampling_ratio_martingale hX hY m0
  letI : IsProbabilityMeasure Q := (sampling_bias_data hX hY ho hm0 hmass).1
  have hLarge : ∀ t∈sampleTimes, ∀ j<J, Q.real {w | η<obs (gapState X Y (sampleTime (v0 (meshSize g.i) u t) (g.Δ a) j) w) univ} ≤ badMassError P X Y m0 η := by
    intro t ht j hj
    have hend := sample_end (h:=meshSize g.i) hu (by linarith [hh,h4]) h4 ht hD
    exact gap_large_le_bad ho ((sampleTime_mono _ _ hj.le).trans hend) η
  have hHitR : ∀ t∈sampleTimes, ∀ x∈sampleCenters,
      (∫ w, largeWeight X Y (meshSize g.i) u (k α γ) g.bStar H0 c0 C0 C1 R
        (A*η*(tau u)^(-a)) (g.Δ a) J t x w ∂Q) ≤ 4*oscRead Q X Y m0 (meshSize g.i) u R (t,x)+errHit := by
    intro t ht x hx
    let gp : PaperGrid := {g with t:=t.toNNReal}
    have ht0 : 0≤t := by have := ht.1; linarith
    have htc : (gp.t:ℝ)=t := Real.coe_toNNReal _ ht0
    have ht1 : 5/4≤gp.t := NNReal.coe_le_coe.mp (by rw [htc]; exact ht.1)
    have ht2 : gp.t≤3/2 := NNReal.coe_le_coe.mp (by rw [htc]; exact ht.2)
    have hxr : |x|≤2 := abs_le.mpr hx
    have hh := hHit gp.t ht1 ht2 x hxr
    have hh' := paper_hit_real (Unified.Local16.Window05.original_inputs hX).2.2.adapted
      (Unified.Local16.Window05.original_inputs hY).2.2.adapted ho gp ht1 hD0 α γ m0 x R H0 c0 C0 C1 A errHit hA hHitErr hh
    have hqeq : gp.q = g.q := rfl
    have hDeq : gp.Δ a = g.Δ a := rfl
    have hJeq : gp.J a = g.J a := rfl
    simpa only [htc,hqeq,hDeq,hJeq,u,a,J,η,Q] using hh'
  cases L with
  | white W =>
    obtain ⟨Q0,hQ,huQ,_,_⟩ := Strong.white_graph_family B hg
    have hMap : ∀ t μ, (ClosedWindow.terminal t (Q0 μ) : Measure FM)=K t μ := by
      intro t μ
      obtain ⟨X',z,hsol,hm⟩ := hK μ
      rw [ClosedWindow.white_any_ambient hg huQ hsol t,ProbabilityMeasure.toMeasure_map]
      exact hm t
    have hShort' (x : ℝ) (hx : x∈sampleCenters) (j : ℕ) (hj : 0<j) (hj' : j≤J) :
      ShortLaplace Q0 ((j:ℝ≥0)*g.Δ a) η (Metric.ball x (R*Real.sqrt u/4)) a C e :=
      white_inner_short B hg huQ K hMap _ (mul_pos (by exact_mod_cast hj) (SHEG14.FirstHit.samplingDelta_pos (samplingUnit_pos g.i hD0) _ _))
        x R hu (hShort x (abs_le.mpr hx) j hj hj')
    exact white_sample_upper_bracket B hg huQ hX hY hm0 ho hm (g.Δ a) J hJ ha hb.le hM hu hh h4 hΔ hD
      hC hC1 he hR measureReal_nonneg hA hH0 (by norm_num) hHitErr hOB hShort' hLarge hHitR hOsc
  | @marked δ W =>
    obtain ⟨Q0,hQ,huQ,_,_⟩ := Strong.marked_graph_family δ B hg
    have hMap : ∀ t μ, (ClosedWindow.terminal t (Q0 μ) : Measure FM)=K t μ := by
      intro t μ
      obtain ⟨X',z,hsol,hm⟩ := hK μ
      rw [ClosedWindow.marked_any_ambient hg huQ hsol t,ProbabilityMeasure.toMeasure_map]
      exact hm t
    have hShort' (x : ℝ) (hx : x∈sampleCenters) (j : ℕ) (hj : 0<j) (hj' : j≤J) :
      ShortLaplace Q0 ((j:ℝ≥0)*g.Δ a) η (Metric.ball x (R*Real.sqrt u/4)) a C e :=
      marked_inner_short δ B hg huQ K hMap _ (mul_pos (by exact_mod_cast hj) (SHEG14.FirstHit.samplingDelta_pos (samplingUnit_pos g.i hD0) _ _))
        x R hu (hShort x (abs_le.mpr hx) j hj hj')
    exact marked_sample_upper_bracket δ B hg huQ hX hY hm0 ho hm (g.Δ a) J hJ ha hb.le hM hu hh h4 hΔ hD
      hC hC1 he hR measureReal_nonneg hA hH0 (by norm_num) hHitErr hOB hShort' hLarge hHitR hOsc

end Unified.DotTakeover.SampleUpper
#print axioms Unified.DotTakeover.SampleUpper.fixed_ordinary_sample_bracket

