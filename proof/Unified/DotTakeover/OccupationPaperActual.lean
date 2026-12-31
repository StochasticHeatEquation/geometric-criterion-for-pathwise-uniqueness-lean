import Unified.DotTakeover.OccupationSharedReaders
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.Occupation
open Unified.DotTakeover.SampleUpper
open Unified.DotTakeover.EarlyWindow (sampleTimes)
open Unified.Local16.Window05 (k massPower)
open G23.JointLaw (WhiteLaw MarkedLaw Joint WhiteData MarkedData)
open SHEG14.FirstHit (PaperGrid meshSize samplingUnit_pos samplingUnit_le_one samplingCount_mul_le sampling_ratio_martingale
  sampling_bias_data sampling_bad_mass_tendsto badMassError)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard
set_option maxHeartbeats 1200000

def paperOccEvent {Ω : Type*} (Y : Paths.Process Ω) (g : PaperGrid) (α γ H0 c0 C0 C1 R x : ℝ) (j : ℕ) : Set Ω :=
  earlySet Y (meshSize g.i) g.q (k α γ) H0 c0 C0 g.t x ∩
  goodSet Y (meshSize g.i) g.q (k α γ) g.bStar C1 R (g.Δ (massPower α γ)) g.t x j

def paperOccTime (g : PaperGrid) (α γ : ℝ) (j : ℕ) : ℝ≥0 :=
  sampleTime (v0 (meshSize g.i) g.q g.t) (g.Δ (massPower α γ)) j

def paperOccPost {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (X Y : Paths.Process Ω)
    (g : PaperGrid) (α γ H0 c0 C0 C1 R x : ℝ) (H : ℕ→Set Ω) : ℝ :=
  let I := paperOccEvent Y g α γ H0 c0 C0 C1 R x
  ∫ w, postHitReal (g.J (massPower α γ)) (fun j => I j∩H j) I
    (fun j w => (piMass X Y (paperOccTime g α γ j) (Metric.ball x (R*Real.sqrt g.q/4)) w).toReal) w ∂Q

def paperOccFirst {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (X Y : Paths.Process Ω)
    (g : PaperGrid) (α γ H0 c0 C0 C1 R x : ℝ) (H : ℕ→Set Ω) : ℝ :=
  let I := paperOccEvent Y g α γ H0 c0 C0 C1 R x
  ∫ w, firstWeightReal (g.J (massPower α γ)) (fun j => I j∩H j)
    (fun j w => (piMass X Y (paperOccTime g α γ j) (Metric.ball x (R*Real.sqrt g.q/2)) w).toReal) w ∂Q

/-- The actual original occupation bound, arbitrary adapted first-hit
events, both driver branches, exact physical grid and actual ordinary
short-Laplace kernel. The maximal-mass term is the verified V20 one. -/
theorem actual_occupation_paper_bound {α γ : ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {L : ClockRoot.Driver P F α} {B : Strong.Fixed α} {X Y : Paths.Process Ω} {ux uy : Paths.Field Ω} {μ ν : FM}
    (adm : RootAux.Admissible α γ)
    (hX : SchemePath L B.scheme γ μ X ux) (hY : SchemePath L B.scheme γ ν Y uy)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure)
    {d : ℝ} (hd : 0<d) (heq : (μ.mass:ℝ)-(ν.mass:ℝ)=d)
    (g : PaperGrid) (hi : 2≤g.i) (hD0 : 4≤g.D0) (hJ : 0<g.J (massPower α γ)) (hb : 0<g.bStar)
    (ht : 5/4≤g.t) (ht' : g.t≤3/2)
    (H0 c0 C0 C1 R x C M e : ℝ) (hH0 : 1≤H0) (hC1 : 0≤C1) (hR : 8≤R)
    (hC : 0≤C) (hM : 0<M) (he : 0≤e) (H : ℕ→Set Ω) (hH : ∀ j, MeasurableSet[F (paperOccTime g α γ j)] (H j))
    (hShort : ∀ j : ℕ, 0<j → j≤g.J (massPower α γ) →
      Unified.Hit27.ShortError ((ordinaryRealizedKernel adm L B) ((j:ℝ≥0)*g.Δ (massPower α γ)))
        (innerTest x R g.q g.bStar) ((j:ℝ)*(g.Δ (massPower α γ):ℝ)) (massPower α γ) C e) :
    let Q := Bias.law P (ratio X Y d) 2
    let u := (g.q:ℝ)
    let a := massPower α γ
    let η := u^g.bStar
    let J := g.J a
    paperOccPost Q X Y g α γ H0 c0 C0 C1 R x H ≤
      (1+Real.exp (C1+1)*C)*(1+Real.log J)*paperOccFirst Q X Y g α γ H0 c0 C0 C1 R x H +
      Real.exp (C1+1)*tailConstant (admissible_massPower_ge_one adm) hb.le hM*u^M+
      (J:ℝ)^2*(Real.exp (C1+1)*η*e*d⁻¹+badMassError P X Y d η) := by
  intro Q u a η J
  let B0 := v0 (meshSize g.i) u g.t
  let Δ := g.Δ a
  let I := paperOccEvent Y g α γ H0 c0 C0 C1 R x
  let K := ordinaryRealizedKernel adm L B
  have hK := ordinary_realized_kernel adm L B
  have ha : 1≤a := admissible_massPower_ge_one adm
  have hu : 0<u := NNReal.coe_pos.mpr (samplingUnit_pos g.i hD0)
  have hu' : u≤1 := by exact_mod_cast samplingUnit_le_one g.i hD0
  have hΔ : (Δ:ℝ)=η^(1/a) := paper_delta_eq g hD0 a
  have hD : (J:ℝ)*(Δ:ℝ) ≤ tau u := by
    have h := NNReal.coe_le_coe.mpr (samplingCount_mul_le (samplingUnit_pos g.i hD0) g.bStar a)
    rw [← show (g.τ:ℝ)=tau u from SHEG14.FirstHit.samplingTau_eq g.q]
    exact_mod_cast h
  have hh := paper_mesh_small g hi
  have h4 := paper_four_q g hD0
  have ht'' : (g.t:ℝ)∈sampleTimes := ⟨by exact_mod_cast ht,by exact_mod_cast ht'⟩
  have hT : sampleTime B0 Δ J≤2 := sample_end hu (by linarith) h4 ht'' hD
  have hm := sampling_ratio_martingale hX hY d
  letI : IsProbabilityMeasure Q := (sampling_bias_data hX hY ho hd heq).1
  have hy := (Unified.Local16.Window05.original_inputs hY).2.2.adapted
  have hI : ∀ j, MeasurableSet[F (sampleTime B0 Δ j)] (I j) := by
    intro j
    refine (F.mono ?_ _ (earlySet_meas hy hu hH0)).inter (goodSet_meas hy hu Δ g.t x j)
    change B0≤sampleTime B0 Δ j
    unfold sampleTime
    exact le_add_of_nonneg_right (by positivity)
  have hwin : ∀ j<J, ∀ᵐ w ∂P, w∈I j → obs (Y (sampleTime B0 Δ j) w) (Metric.ball x (R*Real.sqrt u))≤C1*η := by
    intro j hj
    exact Eventually.of_forall fun w hw => hw.2.1
  have hLarge : ∀ j<J, Q.real {w | η<obs (gapState X Y (sampleTime B0 Δ j) w) univ} ≤ badMassError P X Y d η :=
    fun j hj => gap_large_le_bad ho ((sampleTime_mono B0 Δ hj.le).trans hT) η
  cases L with
  | white W =>
    obtain ⟨Q0,hQ0,huQ,_,_⟩ := Strong.white_graph_family B adm
    have hMap : ∀ t μ, (ClosedWindow.terminal t (Q0 μ):Measure FM)=K t μ := by
      intro t μ
      obtain ⟨X',z,hsol,hm'⟩ := hK μ
      rw [ClosedWindow.white_any_ambient adm huQ hsol t,ProbabilityMeasure.toMeasure_map]
      exact hm' t
    have hShort' (j : ℕ) (hj : 0<j) (hj' : j≤J) :
        ShortLaplace Q0 ((j:ℝ≥0)*Δ) η (Metric.ball x (R*Real.sqrt u/4)) a C e :=
      white_inner_short B adm huQ K hMap _ (mul_pos (by exact_mod_cast hj)
        (SHEG14.FirstHit.samplingDelta_pos (samplingUnit_pos g.i hD0) _ _)) x R hu (hShort j hj hj')
    exact white_occupation_original B adm huQ hX hY hd ho hm B0 Δ J hJ hT ha hb.le hM hu hu' hΔ
      hC hC1 he hR hD measureReal_nonneg x I H hI hH hwin hShort' hLarge
  | @marked δ W =>
    obtain ⟨Q0,hQ0,huQ,_,_⟩ := Strong.marked_graph_family δ B adm
    have hMap : ∀ t μ, (ClosedWindow.terminal t (Q0 μ):Measure FM)=K t μ := by
      intro t μ
      obtain ⟨X',z,hsol,hm'⟩ := hK μ
      rw [ClosedWindow.marked_any_ambient adm huQ hsol t,ProbabilityMeasure.toMeasure_map]
      exact hm' t
    have hShort' (j : ℕ) (hj : 0<j) (hj' : j≤J) :
        ShortLaplace Q0 ((j:ℝ≥0)*Δ) η (Metric.ball x (R*Real.sqrt u/4)) a C e :=
      marked_inner_short δ B adm huQ K hMap _ (mul_pos (by exact_mod_cast hj)
        (SHEG14.FirstHit.samplingDelta_pos (samplingUnit_pos g.i hD0) _ _)) x R hu (hShort j hj hj')
    exact marked_occupation_original δ B adm huQ hX hY hd ho hm B0 Δ J hJ hT ha hb.le hM hu hu' hΔ
      hC hC1 he hR hD measureReal_nonneg x I H hI hH hwin hShort' hLarge
end Unified.DotTakeover.Occupation
#print axioms Unified.DotTakeover.Occupation.actual_occupation_paper_bound

