import Unified.DotTakeover.OccupationCore
import Unified.DotTakeover.OccupationRestart
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.Occupation
open Strong (Fixed)
open G23.JointLaw (Joint WhiteData MarkedData WhiteLaw MarkedLaw)
open ClosedWindow (terminal white_any_ambient marked_any_ambient)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob G23.JointLaw.Space.complete G23.JointLaw.Space.rc

def heatObs (μ : FM) (d : ℝ) (B : Set ℝ) : ℝ :=
  ∫ x in B, HeatStart.evolve μ d x

def Fval {E : Type} [MeasurableSpace E] (Q : FM → ProbabilityMeasure (Joint E))
    (d : ℝ≥0) (η : ℝ) (B : Set ℝ) (μ : FM) : ℝ :=
  ∫ ν, laplace η B ν ∂(terminal d (Q μ) : Measure FM)

theorem obs_meas (B : Set ℝ) (hB : MeasurableSet B) :
    Measurable (obs · B) := by
  unfold obs Measure.real
  exact ((Measure.measurable_coe hB).comp measurable_subtypeVal).ennreal_toReal

theorem obs_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → FM} (mZ : Measurable Z) (iZ : Integrable (fun w => ((Z w).mass : ℝ)) P)
    {B : Set ℝ} (hB : MeasurableSet B) : Integrable (fun w => obs (Z w) B) P := by
  apply iZ.mono' ((obs_meas B hB).comp mZ).aestronglyMeasurable
  filter_upwards with w
  change ‖obs (Z w) B‖ ≤ _
  rw [Real.norm_of_nonneg (observ_nonneg _ _)]
  exact (obs_le_mass (Z w) B).trans_eq (by simp [obs,Measure.real,← FiniteMeasure.ennreal_mass])

theorem laplace_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Z : Ω → FM} (mZ : Measurable Z) {η : ℝ} (hη : 0 < η) {B : Set ℝ} (hB : MeasurableSet B) :
    Integrable (fun w => laplace η B (Z w)) P := by
  apply (integrable_const (1:ℝ)).mono' ((laplace_meas B hB).comp mZ).aestronglyMeasurable
  exact ae_of_all _ fun w => by
    change ‖laplace η B (Z w)‖ ≤ 1
    rw [Real.norm_of_nonneg (laplace_bounds hη B (Z w)).1]
    exact (laplace_bounds hη B (Z w)).2

theorem heatObs_add (μ ν : FM) {d : ℝ} (hd : 0 < d) (B : Set ℝ) :
    heatObs (μ+ν) d B = heatObs μ d B+heatObs ν d B := by
  unfold heatObs
  have h (x : ℝ) : HeatStart.evolve (μ+ν) d x = HeatStart.evolve μ d x+HeatStart.evolve ν d x := by
    unfold HeatStart.evolve
    change (∫ y, heatKernel d (x-y) ∂(μ.toMeasure+ν.toMeasure)) = _
    exact integral_add_measure (HeatStart.slice_integrable μ hd x) (HeatStart.slice_integrable ν hd x)
  simp_rw [h]
  exact integral_add (HeatStart.integrable μ hd).integrableOn (HeatStart.integrable ν hd).integrableOn

theorem heatObs_mean {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a γ : ℝ} {d : ClockRoot.Driver P F a} {b : SHEClosed.Conditional.Scheme a}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FM}
    (sol : SchemePath d b γ μ X u) {v : ℝ≥0} (hv : 0 < v) {B : Set ℝ} (hB : MeasurableSet B) :
    Integrable (fun w => obs (X v w) B) P ∧
      (∫ w, obs (X v w) B ∂P) = heatObs μ v B := by
  have mX : Measurable (X v) := (Strong.path_equation sol).2.1.adapted.measurable
  have hr := (regularized_bounds sol (B:=μ.mass) le_rfl).1.heat
  have hX : Integrable (fun w => obs (X v w) B) P := obs_integrable mX (hr.martingale.integrable v) hB
  refine ⟨hX,?_⟩
  have hmean := congrArg (fun R : Measure ℝ => R B) (hr.mean v)
  rw [Measure.bind_apply (f:=fun w => (X v w).toMeasure) hB (measurable_subtypeVal.comp mX).aemeasurable,
    RegularizedBounds.heatMeasure,if_neg hv.ne',withDensity_apply _ hB] at hmean
  have he : ENNReal.ofReal (∫ w, obs (X v w) B ∂P) = ENNReal.ofReal (heatObs μ v B) := by
    rw [ofReal_integral_eq_lintegral_ofReal hX (ae_of_all _ fun _ => observ_nonneg _ _),heatObs,
      ofReal_integral_eq_lintegral_ofReal (HeatStart.integrable μ (NNReal.coe_pos.mpr hv)).integrableOn
        (ae_of_all _ fun _ => HeatStart.nonneg _ _ _)]
    simp only [obs,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact hmean
  have he' := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => observ_nonneg _ _),
    ENNReal.toReal_ofReal (show 0 ≤ heatObs μ v B by exact integral_nonneg fun _ => HeatStart.nonneg _ _ _)] at he'
  exact he'

theorem law_laplace_compare {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → FM} (mX : Measurable X) (mY : Measurable Y) {B : Set ℝ}
    (iX : Integrable (fun w => obs (X w) B) P) (iY : Integrable (fun w => obs (Y w) B) P)
    (hB : MeasurableSet B) {η : ℝ} (hη : 0 < η)
    (ord : ∀ᵐ w ∂P, (Y w).toMeasure ≤ (X w).toMeasure) :
    0 ≤ (∫ w, laplace η B (Y w) ∂P)-(∫ w, laplace η B (X w) ∂P) ∧
    η*((∫ w, laplace η B (Y w) ∂P)-(∫ w, laplace η B (X w) ∂P)) ≤
      (∫ w, obs (X w) B ∂P)-(∫ w, obs (Y w) B ∂P) := by
  have iLX := laplace_integrable mX hη hB (P:=P)
  have iLY := laplace_integrable mY hη hB (P:=P)
  rw [← integral_sub iLY iLX,← integral_const_mul,← integral_sub iX iY]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ord] with w ho
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [(div_le_div_of_nonneg_right (obs_mono (X w) (Y w) ho B) hη.le)]))
  · apply integral_mono_ae ((iLY.sub iLX).const_mul η) (iX.sub iY)
    filter_upwards [ord] with w ho
    exact laplace_gap_lipschitz hη (observ_nonneg _ _) (obs_mono (X w) (Y w) ho B)

theorem white_laplace_compare (b : Fixed 2) {γ : ℝ} (hγ : RootAux.Admissible 2 γ)
    {Q : FM → ProbabilityMeasure (Joint WhiteData)}
    (huQ : ∀ μ R, WhiteLaw.{0} b.regular γ μ R → R = Q μ)
    (μ ν : FM) {v : ℝ≥0} (hv : 0 < v) {η : ℝ} (hη : 0 < η)
    {B : Set ℝ} (hB : MeasurableSet B) :
    0 ≤ Fval Q v η B μ-Fval Q v η B (μ+ν) ∧
      η*(Fval Q v η B μ-Fval Q v η B (μ+ν)) ≤ heatObs ν v B := by
  let M : Bool → FM := fun i => if i then μ+ν else μ
  obtain ⟨S,_,W,X,u,hx,ho⟩ := Strong.white_common M b hγ
  have mY : Measurable (X false v) := (hx false).data.adapted.measurable
  have mX : Measurable (X true v) := (hx true).data.adapted.measurable
  have hle : (M false).toMeasure ≤ (M true).toMeasure := by
    change μ.toMeasure ≤ μ.toMeasure+ν.toMeasure
    intro A
    simp only [Measure.add_apply]
    exact le_self_add
  have ord := ho.mono fun w hw => hw false true hle v
  obtain ⟨iy,hy⟩ := heatObs_mean (d:=.white W) (hx false) hv hB
  obtain ⟨ix,hx'⟩ := heatObs_mean (d:=.white W) (hx true) hv hB
  have hh := law_laplace_compare mX mY ix iy hB hη ord
  have hF (i : Bool) : Fval Q v η B (M i) = ∫ w, laplace η B (X i v w) ∂S.P := by
    unfold Fval
    rw [white_any_ambient hγ huQ (hx i) v,ProbabilityMeasure.toMeasure_map]
    exact integral_map (((hx i).data.adapted v).mono (S.ℱ.le v) le_rfl).aemeasurable (laplace_meas B hB).aestronglyMeasurable
  rw [← hF false,← hF true,hx',hy] at hh
  change _ ∧ _ ≤ heatObs (μ+ν) v B-heatObs μ v B at hh
  rw [heatObs_add μ ν (NNReal.coe_pos.mpr hv),add_sub_cancel_left] at hh
  exact hh

theorem marked_laplace_compare (δ : Stable.Index) (b : Fixed δ.val) {γ : ℝ} (hγ : RootAux.Admissible δ.val γ)
    {Q : FM → ProbabilityMeasure (Joint MarkedData)}
    (huQ : ∀ μ R, MarkedLaw.{0} (α:=δ) b.regular γ μ R → R = Q μ)
    (μ ν : FM) {v : ℝ≥0} (hv : 0 < v) {η : ℝ} (hη : 0 < η)
    {B : Set ℝ} (hB : MeasurableSet B) :
    0 ≤ Fval Q v η B μ-Fval Q v η B (μ+ν) ∧
      η*(Fval Q v η B μ-Fval Q v η B (μ+ν)) ≤ heatObs ν v B := by
  let M : Bool → FM := fun i => if i then μ+ν else μ
  obtain ⟨S,_,D,X,u,hx,ho⟩ := Strong.marked_common M δ b hγ
  have mY : Measurable (X false v) := (hx false).data.adapted.measurable
  have mX : Measurable (X true v) := (hx true).data.adapted.measurable
  have hle : (M false).toMeasure ≤ (M true).toMeasure := by
    change μ.toMeasure ≤ μ.toMeasure+ν.toMeasure
    intro A
    simp only [Measure.add_apply]
    exact le_self_add
  have ord := ho.mono fun w hw => hw false true hle v
  obtain ⟨iy,hy⟩ := heatObs_mean (d:=.marked D) (hx false) hv hB
  obtain ⟨ix,hx'⟩ := heatObs_mean (d:=.marked D) (hx true) hv hB
  have hh := law_laplace_compare mX mY ix iy hB hη ord
  have hF (i : Bool) : Fval Q v η B (M i) = ∫ w, laplace η B (X i v w) ∂S.P := by
    unfold Fval
    rw [marked_any_ambient hγ huQ (hx i) v,ProbabilityMeasure.toMeasure_map]
    exact integral_map (((hx i).data.adapted v).mono (S.ℱ.le v) le_rfl).aemeasurable (laplace_meas B hB).aestronglyMeasurable
  rw [← hF false,← hF true,hx',hy] at hh
  change _ ∧ _ ≤ heatObs (μ+ν) v B-heatObs μ v B at hh
  rw [heatObs_add μ ν (NNReal.coe_pos.mpr hv),add_sub_cancel_left] at hh
  exact hh

end Unified.DotTakeover.Occupation
#print axioms Unified.DotTakeover.Occupation.heatObs_mean
#print axioms Unified.DotTakeover.Occupation.law_laplace_compare
#print axioms Unified.DotTakeover.Occupation.white_laplace_compare

#print axioms Unified.DotTakeover.Occupation.marked_laplace_compare

