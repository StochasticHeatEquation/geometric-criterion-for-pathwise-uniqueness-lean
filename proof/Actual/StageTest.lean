import Actual.StageCadlag
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Slice
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open PathSpace Driven
open scoped CompactlySupported
variable {t : ℝ≥0} {b : Scheme a}
attribute [local instance] measure_borel measure_countable
variable [IsProbabilityMeasure P] (D : MarkedPRM δ P F) (L : Layer δ k)
  (μ : FiniteMeasure ℝ) (b : Scheme a) (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)
local notation "vₖ" => stage D L μ b hk hg
variable [F.IsComplete P]
local notation "Xₖ" => finitePath D L μ b hk hg

omit [F.IsComplete P] in
theorem pre_value {g : Test} (h : Good g)
    (hz : ∀ z : ℝ≥0 × ℝ, z.1 ∉ Ioc 0 t → g z = 0)
    (hv : Paths.PredictableField F.predictable v) :
    pre D L b γ v g = D.value (lift (weight L) (part b γ g (slices v) k)) t := by
  obtain ⟨n,hn⟩ := exists_nat_gt t
  have hn' : Within n g := fun z h' => hz z fun h => h' ⟨h.1,h.2.trans_lt hn⟩
  rw [pre_eq D L b γ h hn' hv]
  funext ω
  let G := fun z : Point => lift (weight L) (part b γ g (slices v) k) (ω,z)
  have he (ν : Measure Point) (r : ℝ≥0) (hr : t ≤ r) :
      (∫ z in {z : Point | z.1 ≤ r}, G z ∂ν) = ∫ z, G z ∂ν := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z h'
    simp [G,lift,part,hz (z.1,z.2.1) (fun h => h' (h.2.trans hr))]
  exact congrArg₂ (· - ·) ((he (D.N ω) _ hn.le).trans (he _ _ le_rfl).symm)
    ((he (intensity δ) _ hn.le).trans (he _ _ le_rfl).symm)

open scoped symmDiff in
theorem stage_adapted (h : Admissible a γ) : Adapted F Xₖ := by
  intro t
  refine @measurable_readings Ω (F t) (Xₖ t) fun i => ?_
  let f := probe i
  let g := endTest true t f
  have hv := stage_pred D L μ b hk hg
  obtain ⟨n,hn⟩ := exists_nat_gt t
  have hw := active_window L b h (end_good true t f) (end_within hn f) hv
  have hp : Measurable[F t] (pre D L b γ vₖ g) := by
    rw [pre_value D L b (end_good true t f) (t:=t) (fun _ hz => indicator_of_notMem hz _) hv]
    exact D.value_adapted hw t
  let Y := fun ω => (∫ x, HeatStart.evolve μ (t+1/(k:ℝ)) x * f x) + pre D L b γ vₖ g ω
  have hY : Measurable[F t] Y := measurable_const.add hp
  have he : (fun ω => readings (Xₖ t ω) i) =ᵐ[P] Y :=
    (stage_trace D L μ b hk hg).mono fun _ hw => hw t f
  intro U hU
  have hs : (fun ω => readings (Xₖ t ω) i) ⁻¹' U =ᵐ[P] Y ⁻¹' U :=
    he.mono fun ω hw => by simp [hw]
  exact ((hY hU).symmDiff (Filtration.IsComplete.measurableSet_of_null
    (measure_symmDiff_eq_zero_iff.mpr hs.symm) t)).congr (symmDiff_symmDiff_cancel_left _ _)

theorem finite_weak :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ f g : ℝ →ᵇ ℝ, Probe f g →
      IntegrableOn (fun r : ℝ => ∫ x, g x ∂Xₖ r.toNNReal ω) (Ioc 0 (t:ℝ)) ∧
      (∫ x, f x ∂Xₖ t ω) = (∫ x, f x ∂Xₖ 0 ω) +
        1/2 * (∫ r in Ioc (0:ℝ) (t:ℝ), ∫ x, g x ∂Xₖ r.toNNReal ω) +
        pre D L b γ vₖ (block 0 t f) ω := by
  have hv := stage_pred D L μ b hk hg
  have hI := height_int hv (represented_local coords (stage_rep D L μ b hk hg) hv)
  filter_upwards [stage_cadlag D L μ b hk hg,finite_identity D L μ b hk hg,hI]
    with ω hc hw hi t f g hp
  have he : (fun r : ℝ => ∫ x, g x ∂Xₖ r.toNNReal ω) =ᵐ[volume.restrict (Ioc 0 (t:ℝ))]
      (fun r => ∫ x, (vₖ r.toNNReal ω x:ℝ) * g x) := by
    filter_upwards [ae_restrict_of_ae (current_eq_left hc.1), ae_restrict_mem measurableSet_Ioc]
      with r hr hs
    have h := (hc.2 r.toNNReal (Real.toNNReal_pos.mpr hs.1)).1
    rw [hr,h,Paths.densityMeasure,integral_withDensity_eq_integral_smul
      (field_at (eval_field hv ω) r.toNNReal)]
    rfl
  refine ⟨(flow_integral g.continuous.measurable g.norm_coe_le_norm hi t).1.congr he.symm,?_⟩
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with ht|ht
  · subst t
    simp [pre,finiteNoise,finiteRead,block]
  rw [integral_congr_ae he,at_positive D L μ b hk hg ht,at_zero,spread_test]
  exact (hw t ht).2 f g hp

end SHEClosed.Actual.Slice
