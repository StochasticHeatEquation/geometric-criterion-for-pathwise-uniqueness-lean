import DF5R4WhiteCost
import DF5R4WhiteStopped

/-! Gaussian space-time L² norm, first moment. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window.White
open scoped Unified.Conv
open Couple.Lip
set_option maxHeartbeats 800000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {γ B k x : ℝ}
    {μ ν : FiniteMeasure ℝ} {T : ℝ≥0} {g : Mild.Test} {I : ℝ≥0 → Ω → ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {ρ : Ω → WithTop ℝ≥0} {M L : ℝ≥0 → Ω → Conv.Space}

theorem white_uniform_budget (px : Shift.WhiteEvolution W γ ξ X u) (T : ℝ≥0)
    (hm : (∫⁻ ω, massInt u T ω ∂P) < ∞)
    (hi : Integrable (fun ω => (ξ ω : Measure ℝ).real univ) P) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n, (∫⁻ ω, sectionNorm (cutTime u n) u T ω ∂P) ≤ B := by
  have hu := px.paths.predictable
  have ha := (show (0:ℝ) < 2 by norm_num)
  have hg := (one_div_pos.mpr ha).trans_le px.admissible.1
  obtain ⟨C,hC⟩ := Conv.atom_bdd T
  let d := (‖C‖ₑ ^ (2:ℝ) * 2) ^ (1/(2:ℝ))
  let K := ENNReal.ofReal (Tail.gaussConst 1) * d
  let g := fun ω => ‖C * (ξ ω : Measure ℝ).real univ‖ₑ
  have hi' := hi.const_mul C
  have hgf : (∫⁻ ω, g ω ∂P) < ∞ := hi'.hasFiniteIntegral
  let b := 1 + (∫⁻ ω, massInt u T ω ∂P) + ∫⁻ ω, g ω ∂P
  have hd : d ≠ ∞ := by unfold d; finiteness
  have hk : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd
  have hb : b ≠ ∞ := by unfold b; finiteness
  refine ⟨2*b + allowance K γ,ENNReal.add_ne_top.mpr ⟨by finiteness,
    allowance_fin hk hg px.admissible.2⟩,fun n => ?_⟩
  let σ := cutTime u n
  have hs := cut_stop hu n
  let R := budget σ u T
  have mr : Measurable R := (measurable_const.add (massInt_meas hu T)).add (cut_meas hs hu T)
  have eq : (∫⁻ ω, R ω ∂P) = 1 + (∫⁻ ω, massInt u T ω ∂P) +
      ∫⁻ ω, sectionNorm σ u T ω ∂P := by
    unfold R budget
    rw [lintegral_add_right _ (show Measurable (sectionNorm σ u T) from cut_meas hs hu T),lintegral_add_left measurable_const,
      lintegral_const,measure_univ,mul_one]
  have fin : (∫⁻ ω, R ω ∂P) ≠ ∞ := by
    rw [eq]
    exact ENNReal.add_ne_top.mpr ⟨by finiteness,section_fin hu n T⟩
  refine le_trans (show (∫⁻ ω, sectionNorm σ u T ω ∂P) ≤ ∫⁻ ω, R ω ∂P
    by rw [eq]; exact le_add_self) (absorption hg px.admissible.2 hk fin ?_)
  obtain ⟨M,j,hx⟩ := px.mild T
  have hp := keep_pred hs hu T γ
  obtain ⟨L,l⟩ := Tail.walsh_exists Conv.basis W hp (white_keep_fin px T σ)
  have hc : (∫⁻ ω, Tail.clock (2:ℝ) 0 T (keep T γ σ u) ω ^ (1/(2:ℝ)) ∂P) ≤
      d * ∫⁻ ω, R ω ^ γ ∂P := by
    rw [← lintegral_const_mul' _ _ hd]
    apply lintegral_mono_ae
    filter_upwards [ae_lt_top mr fin] with ω hw
    exact white_cut_clock px.admissible.1 px.admissible.2 hu hs T hC ω hw.ne
  have hl := l.gaussian_maximal_clock (G:=univ) MeasurableSet.univ (q:=1) le_rfl
  simp only [Measure.restrict_univ,ENNReal.rpow_one] at hl
  have hL : (∫⁻ ω, Tail.maximum 0 T L ω ∂P) ≤ K * ∫⁻ ω, R ω ^ γ ∂P := by
    rw [show K = ENNReal.ofReal (Tail.gaussConst 1)*d from rfl,mul_assoc]
    exact hl.trans (mul_le_mul_right hc _)
  have hq : (∫⁻ ω, sectionNorm σ u T ω ∂P) ≤ ∫⁻ ω, g ω + Tail.maximum 0 T L ω ∂P := by
    refine (lintegral_mono_ae (white_cut_output px hs j hx l)).trans (lintegral_mono fun ω => ?_)
    apply add_le_add_left
    have h := norm_integral_le_of_norm_le_const (μ := (ξ ω).toMeasure) (f := Conv.atom T 0)
      (ae_of_all _ (hC 0))
    unfold g
    rw [← ofReal_norm,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h.trans (Real.le_norm_self _))
  rw [lintegral_add_left' (show AEMeasurable g P from hi'.aestronglyMeasurable.aemeasurable.eNorm)] at hq
  rw [eq,show b = 1 + (∫⁻ ω, massInt u T ω ∂P) + (∫⁻ ω, g ω ∂P) from rfl,add_assoc (1+_) _ _]
  exact add_le_add_right (hq.trans (add_le_add_right hL _)) _

theorem white_evolution_mean (px : Shift.WhiteEvolution W γ ξ X u) (T : ℝ≥0)
    (hmass : (∫⁻ ω, massInt u T ω ∂P) < ∞)
    (hi : Integrable (fun ω => (ξ ω : Measure ℝ).real univ) P) :
    SpaceMean P u T := by
  have hu := px.paths.predictable
  obtain ⟨B,hB,hb⟩ := white_uniform_budget px T hmass hi
  refine lt_of_le_of_lt (bound_fatou (V := fun n => sectionNorm (cutTime u n) u T)
    (fun n => (cut_meas (cut_stop hu n) hu T).aemeasurable) hb ?_) (lt_top_iff_ne_top.mpr hB)
  obtain ⟨M,_,hx⟩ := px.mild T
  filter_upwards [hx] with ω hw
  have hm : MemLp (slice (realField u) ω) 2 (Clock.spaceTime T) := by
    rw [Conv.spaceTime_eq]
    refine (hw.1.restrict _).ae_eq ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
    rw [Conv.field,indicator_of_mem hp]
    rfl
  have hp : PredictableField F (realField u) := val_pred hu
  have he := hm.eLpNorm_lt_top
  rw [norm_energy hp] at he
  have ht : pathEnergy (realField u) T ω ≠ ∞ := by
    intro hh
    rw [hh, ENNReal.top_rpow_of_pos (by norm_num)] at he
    exact lt_irrefl _ he
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with l hl
  have hs : (T : WithTop ℝ≥0) ≤ cutTime u l ω := by
    rw [cutTime,← not_lt, energyStop_lt_iff]
    rintro ⟨s,hst,h⟩
    exact (hn.trans_le (Nat.cast_le.mpr hl)).not_ge (h.le.trans (pathEnergy_mono _ _ hst.le))
  have eq : slice (stopField (cutTime u l) (realField u)) ω =ᵐ[Clock.spaceTime T]
      slice (realField u) ω := by
    rw [Conv.spaceTime_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p h
    have h1 := Real.toNNReal_pos.mpr h.1
    have h2 := (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr h.2)).trans hs
    simp only [slice,stopField,ite_eq_left (And.intro h1 h2)]
  rw [sectionNorm,eLpNorm_congr_ae eq,eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)
    hm.aestronglyMeasurable,ENNReal.toReal_ofNat]
  rfl

theorem white_space_mean (px : Gaussian.Solution W γ μ X u) (T : ℝ≥0) : SpaceMean P u T :=
  white_evolution_mean (Shift.white_of_solution px) T (white_mass_fin px T)
    (integrable_const _)

theorem linear_no_space (px : Gaussian.Solution W γ μ X u) (py : Gaussian.Solution W γ ν Y v)
    (pos : PositiveWindows W)
    {l d : ℝ} (hl : 0 < l) (hd : 0 < d) (x : ℝ) (bal : k*(2-2*γ) = (3-2)/2)
    (hB : 0 < B) (hsmall : B ≤ whiteThreshold) :
    witness (F (l-400*d).toNNReal) (F l.toNNReal) P
      (height u d k (fun _ => l) x - height v d k (fun _ => l) x)
      (variationHeat (startAt (X l.toNNReal) (Y l.toNNReal) d k x))
      (rawClock u v 2 γ B k d (fun _ => l) x) 2 (errorCost (Tail.gaussConst 1)) :=
  physical px py pos (white_space_mean px) (white_space_mean py) hl hd x bal hB hsmall

end Unified.Local20.Window.White

#check @Unified.Local20.Window.White.white_uniform_budget
#print axioms Unified.Local20.Window.White.white_uniform_budget
#check @Unified.Local20.Window.White.white_evolution_mean
#print axioms Unified.Local20.Window.White.white_evolution_mean
#check @Unified.Local20.Window.White.white_space_mean
#print axioms Unified.Local20.Window.White.white_space_mean
#check @Unified.Local20.Window.White.linear_no_space
#print axioms Unified.Local20.Window.White.linear_no_space
