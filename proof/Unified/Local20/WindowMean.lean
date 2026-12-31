import Unified.Local20.WindowAbsorb

/-! Uniform integrability bound on the first moment at energy stops.
The constants may depend on the deterministic horizon and the start. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
open scoped Unified.Conv
open Couple.Lip
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {D : Stable.MarkedPRM a P F} {γ B k x : ℝ}
    {μ ν : FiniteMeasure ℝ} {T : ℝ≥0} {g : Mild.Test} {I : ℝ≥0 → Ω → ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {ρ : Ω → WithTop ℝ≥0} {M L : ℝ≥0 → Ω → Conv.Space}

def cutTime (u : Paths.Field Ω) (n : ℕ) := energyStop (realField u) n

omit [IsProbabilityMeasure P] [F.IsComplete P] in
theorem cut_stop (hu : Paths.PredictableField F.predictable u) (n : ℕ) :
    IsStoppingTime F (cutTime u n) :=
  (val_pred hu).isStoppingTime_energyStop n

omit [F.IsComplete P] in
theorem section_fin (hu : Paths.PredictableField F.predictable u) (n : ℕ) (T : ℝ≥0) :
    (∫⁻ ω, sectionNorm (cutTime u n) u T ω ∂P) ≠ ∞ := by
  have hp : PredictableField F (realField u) := val_pred hu
  have hb (ω) : sectionNorm (cutTime u n) u T ω ≤ (n : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
    rw [sectionNorm,norm_energy (hp.stopField (cut_stop hu n))]
    exact ENNReal.rpow_le_rpow (energy_bound _ _ _ _) (by norm_num)
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hb)
  rw [lintegral_const,measure_univ,mul_one]
  exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by finiteness)).ne

theorem uniform_budget (px : Shift.JumpEvolution D γ ξ X u) (T : ℝ≥0)
    (hm : (∫⁻ ω, massInt u T ω ∂P) < ∞)
    (hi : Integrable (fun ω => (ξ ω : Measure ℝ).real univ) P) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n, (∫⁻ ω, sectionNorm (cutTime u n) u T ω ∂P) ≤ B := by
  have hu := px.paths.predictable
  have ha := zero_lt_one.trans a.property.1
  have hg := (one_div_pos.mpr ha).trans_le px.admissible.1
  obtain ⟨C,hC⟩ := Conv.atom_bdd T
  let d := (‖C‖ₑ ^ a.val * 2) ^ (1/a.val)
  let K := ENNReal.ofReal (stableCost a) * d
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
  obtain ⟨L,l⟩ := Tail.jump_exists Conv.basis D hp MeasurableSet.univ (keep_fin px T σ)
  have hc : (∫⁻ ω, Tail.clock a.val 0 T (keep T γ σ u) ω ^ (1/a.val) ∂P) ≤
      d * ∫⁻ ω, R ω ^ γ ∂P := by
    rw [← lintegral_const_mul' _ _ hd]
    apply lintegral_mono_ae
    filter_upwards [ae_lt_top mr fin] with ω hw
    exact cut_clock a px.admissible.1 px.admissible.2 hu hs T hC ω hw.ne
  have hl := l.moment hp MeasurableSet.univ (G := univ) MeasurableSet.univ le_rfl a.property.1
  simp only [Measure.restrict_univ,ENNReal.rpow_one] at hl
  have hL : (∫⁻ ω, Tail.maximum 0 T L ω ∂P) ≤ K * ∫⁻ ω, R ω ^ γ ∂P := by
    rw [show K = ENNReal.ofReal (stableCost a)*d from rfl,mul_assoc]
    exact hl.trans (mul_le_mul_right hc _)
  have hq : (∫⁻ ω, sectionNorm σ u T ω ∂P) ≤ ∫⁻ ω, g ω + Tail.maximum 0 T L ω ∂P := by
    refine (lintegral_mono_ae (cut_output px hs j hx l)).trans (lintegral_mono fun ω => ?_)
    apply add_le_add_left
    have h := norm_integral_le_of_norm_le_const (μ := (ξ ω).toMeasure) (f := Conv.atom T 0)
      (ae_of_all _ (hC 0))
    unfold g
    rw [← ofReal_norm,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h.trans (Real.le_norm_self _))
  rw [lintegral_add_left' (show AEMeasurable g P from hi'.aestronglyMeasurable.aemeasurable.eNorm)] at hq
  rw [eq,show b = 1 + (∫⁻ ω, massInt u T ω ∂P) + (∫⁻ ω, g ω ∂P) from rfl,add_assoc (1+_) _ _]
  exact add_le_add_right (hq.trans (add_le_add_right hL _)) _

end Unified.Local20.Window
#print axioms Unified.Local20.Window.uniform_budget
