import SHEUnified.K2.MarkedClock
open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction
noncomputable section
namespace SHEUnified.K2
open SHEClosed SHEClosed.Actual SHEClosed.Joint SHEClosed.Conditional
open SHEClosed.Actual.Tight SHEClosed.Actual.Limit
open Unified.Mild Stable Driven PathSpace
open scoped SHEClosed.Actual.Tight

variable {T k : ℕ} {a γ : ℝ} {δ : Index}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {v : Paths.Field Ω}

/-- A count equation before encoding the sample as an element of PathSpace.
There is no regularity assumption on M. In particular the scalar field itself
must represent the sum, even if its encoding would have used the zero default. -/
def CountShots (P : Measure Ω) (N : Set Plane → Ω → ℕ)
    (μ : FiniteMeasure ℝ) (b : Scheme 2) (hk : 0 < k) (γ : ℝ) (v : Paths.Field Ω)
    (T : ℕ) : Prop :=
  ∃ (G : Lp (H T) 2 (P.prod (Clock.spaceTime T)))
    (J : ℕ → Lp (H T) 2 (P.prod (Clock.spaceTime T))) (Z : ℕ → Lp (H T) 2 P)
    (M : Ω → H T),
    (∀ᵐ p ∂P.prod (Clock.spaceTime T), G p =
      (coefficient b γ k p.2.2 (v p.2.1.toNNReal p.1 p.2.2)).toReal •
        kernel T p.2.1.toNNReal p.2.2) ∧
    (∀ j, SimpleCount P (Clock.spaceTime T) T k N (J j) (Z j)) ∧
    Tendsto J atTop (𝓝 G) ∧
    TendstoInMeasure P (fun j ω => Z j ω) atTop M ∧
    ∀ᵐ ω ∂P, ((deterministic T μ hk + M ω : H T) : Plane → ℝ) =ᵐ[Clock.spaceTime T]
      value (slices v ω)


variable {N : Set Plane → Ω → ℕ} {μ : FiniteMeasure ℝ} {b : Scheme 2} {hk : 0 < k}

/-- The usual closed graph definition of the compensated integral suffices.
The equality here is on the supplied scalar field. -/
theorem count_shots_of_graph
    {G : Lp (H T) 2 (P.prod (Clock.spaceTime T))} {Y : Lp (H T) 2 P}
    (hG : ∀ᵐ p ∂P.prod (Clock.spaceTime T), G p =
      (coefficient b γ k p.2.2 (v p.2.1.toNNReal p.1 p.2.2)).toReal •
        kernel T p.2.1.toNNReal p.2.2)
    (hI : (G,Y) ∈ closure {q | SimpleCount P (Clock.spaceTime T) T k N q.1 q.2})
    (hX : ∀ᵐ ω ∂P, ((deterministic T μ hk + Y ω : H T) : Plane → ℝ) =ᵐ[Clock.spaceTime T]
      value (slices v ω)) :
    CountShots P N μ b hk γ v T := by
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp hI
  exact ⟨G,fun j => (f j).1,fun j => (f j).2,Y,hG,hf,(continuous_fst.tendsto _).comp ht,
    tendstoInMeasure_of_tendsto_Lp ((continuous_snd.tendsto _).comp ht),hX⟩

variable [IsProbabilityMeasure P]

/-- Use Fatou with deterministic shifts before the field is known to be valid. -/
theorem count_shots_limit (hs : CountShots P N μ b hk γ v T) :
    ∃ U : Lp (H T) 2 P, (∀ᵐ ω ∂P, (U ω : Plane → ℝ) =ᵐ[Clock.spaceTime T]
      value (slices v ω)) ∧ (∀ w : H T, Integrable (fun ω => ⟪w,U ω⟫) P ∧
        (∫ ω, ⟪w,U ω⟫ ∂P) = ⟪w,deterministic T μ hk⟫) := by
  obtain ⟨G,J,Z,M,_hG,hstep,hJ,hy,hX⟩ := hs
  have hc (j) := cells_moments (of_countSum hk (simple_count_sum hk (hstep j)))
  have ht : Tendsto (fun j => ‖Z j‖^2) atTop (𝓝 (2*‖G‖^2)) :=
    (tendsto_const_nhds.mul (hJ.norm.pow 2)).congr (fun j => (hc j).2.symm)
  have hm : AEStronglyMeasurable M P :=
    hy.aestronglyMeasurable (fun j => (Lp.stronglyMeasurable (Z j)).aestronglyMeasurable)
  obtain ⟨Y,ha,hz,_⟩ := probability_limit hy hm ht (fun j => (hc j).1)
  let d := deterministic T μ hk
  let U := Lp.const 2 P d + Y
  refine ⟨U,?_,?_⟩
  · filter_upwards [Lp.coeFn_add (Lp.const 2 P d) Y,Lp.coeFn_const 2 P d,ha,hX]
      with ω h1 h2 h3 h4
    have hw : U ω = d + M ω := by
      rw [show U = Lp.const 2 P d + Y from rfl,h1,Pi.add_apply,h2,h3] <;> rfl
    rw [hw]
    exact h4
  · intro w
    have hi : (fun ω => ⟪(Lp.const 2 P w) ω,U ω⟫) =ᵐ[P] (fun ω => ⟪w,U ω⟫) := by
      filter_upwards [Lp.coeFn_const 2 P w] with ω hw
      rw [hw]
      rfl
    refine ⟨(L2.integrable_inner (𝕜:=ℝ) _ _).congr hi,?_⟩
    rw [← integral_congr_ae hi,← L2.inner_def,show U = Lp.const 2 P d + Y from rfl,
      inner_add_right,hz,add_zero,L2.inner_def]
    refine Eq.trans ?_ (show (∫ _ : Ω, ⟪w,d⟫ ∂P) = ⟪w,d⟫ by simp)
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 P w,Lp.coeFn_const 2 P d] with ω hw hw'
    rw [hw,hw']
    rfl

/-- Indicator testing as in Actual.StripMean.expected_mean, before constructing X.
Using X here would require the very L¹ path bound that the mean gives. -/
theorem mean_of_raw_rep (μ : FiniteMeasure ℝ) (hk : 0 < k) (T : ℕ) (hv : Paths.PredictableField F.predictable v)
    {U : Lp (H T) 2 P}
    (hr : ∀ᵐ ω ∂P, (U ω : Plane → ℝ) =ᵐ[Clock.spaceTime T] value (slices v ω)) (hexp : ∀ w : H T,
      Integrable (fun ω => ⟪w,U ω⟫) P ∧
      (∫ ω, ⟪w,U ω⟫ ∂P) = ⟪w,deterministic T μ hk⟫) :
    ∀ᵐ z ∂Clock.spaceTime T, (∫⁻ ω, V v ω z ∂P) = Conditional.heat μ (z.1 + 1/(k:ℝ)) z.2 := by
  have : SigmaFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  have hm := V_meas hv
  have h1 : Measurable (fun z => ∫⁻ ω, V v ω z ∂P) := hm.lintegral_prod_left'
  have h2 : Measurable (fun z : Plane => Conditional.heat μ (z.1 + 1/(k:ℝ)) z.2) :=
    (measurable_heat μ).comp (f:=fun z : Plane => (z.1 + 1/(k:ℝ),z.2))
      ((measurable_fst.add measurable_const).prodMk measurable_snd)
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite h1 h2 ?_
  intro S hs hf
  let w : H T := indicatorConstLp 2 hs hf.ne (1:ℝ)
  have he : ∀ᵐ ω ∂P, 0 ≤ ⟪w,U ω⟫ ∧
      ENNReal.ofReal ⟪w,U ω⟫ = ∫⁻ z in S, V v ω z ∂Clock.spaceTime T := by
    filter_upwards [hr] with ω hw
    exact indicator_lint hs hf.ne (U ω) (f:=PathSpace.value (slices v ω)) hw
      (fun z => NNReal.coe_nonneg (v z.1.toNNReal ω z.2))
  obtain ⟨hi,he'⟩ := hexp w
  have ht := (indicator_lint hs hf.ne (deterministic T μ hk) (deterministic_ae T μ hk)
    (fun z => HeatStart.nonneg μ (z.1 + 1/(k:ℝ)) z.2)).2
  have he1 : (∫⁻ ω, ∫⁻ z in S, V v ω z ∂Clock.spaceTime T ∂P) =
      ENNReal.ofReal ⟪w,deterministic T μ hk⟫ := by
    refine (lintegral_congr_ae (he.mono fun _ hw => hw.2.symm)).trans ?_
    exact (ofReal_integral_eq_lintegral_ofReal hi (he.mono fun _ hw => hw.1)).symm.trans
      (congrArg ENNReal.ofReal he')
  refine (lintegral_lintegral_swap (μ:=P) (ν:=(Clock.spaceTime T).restrict S) (f:=V v)
    hm.aemeasurable).symm.trans (he1.trans (ht.trans ?_))
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (strip_ae T)] with z hz
  exact heat_eq μ (add_pos hz.1 (by positivity : 0 < 1/(k:ℝ))) z.2

theorem count_shots_mem (hp : Paths.PredictableField F.predictable v)
    (hn : 2 ≤ k) (hT : 0 < T) (hs : CountShots P N μ b hk γ v T) :
    ∀ᵐ ω ∂P, MemLp (value (slices v ω)) 1 (Clock.spaceTime T) ∧
      MemLp (value (slices v ω)) 2 (Clock.spaceTime T) := by
  obtain ⟨U,hu,hmean⟩ := count_shots_limit hs
  have heat := mean_of_raw_rep μ hk T hp hu hmean
  have hmass : (∫⁻ ω, mass (Clock.spaceTime T) (V v) ω ∂P) = startMass T μ := by
    unfold mass
    rw [lintegral_lintegral_swap (V_meas hp).aemeasurable,lintegral_congr_ae heat,strip_box]
    exact heat_mass μ (by exact_mod_cast hT) hn
  have hm : Measurable (mass (Clock.spaceTime T) (V v)) := (V_meas hp).lintegral_prod_right'
  have hf := ae_lt_top hm (ne_of_eq_of_ne hmass (startMass_fin T μ))
  filter_upwards [hu,hf] with ω hw h1
  have h2 := (memLp_congr_ae hw).mp (Lp.memLp (U ω))
  refine ⟨memLp_one_iff_integrable.mpr ⟨h2.aestronglyMeasurable,?_⟩,h2⟩
  unfold HasFiniteIntegral
  refine lt_of_eq_of_lt ?_ h1
  apply lintegral_congr
  intro z
  rw [value,Real.eNorm_of_nonneg (NNReal.coe_nonneg _)]
  rfl

theorem count_shots_inputs (hp : Paths.PredictableField F.predictable v)
    (hn : 2 ≤ k) (hs : ∀ T : ℕ, 0 < T → CountShots P N μ b hk γ v T) :
    (∀ᵐ ω ∂P, Valid (slices v ω)) ∧
    ∀ T : ℕ, 0 < T → CountEquation P N μ b hk γ v T := by
  have hv : ∀ᵐ ω ∂P, Valid (slices v ω) := by
    have all := ae_all_iff.mpr (fun n : ℕ =>
      count_shots_mem hp hn (Nat.succ_pos n) (hs (n+1) (Nat.succ_pos n)))
    filter_upwards [all] with ω hw
    have hm : Measurable (fun z : Plane => slices v ω z.1.toNNReal z.2) :=
      (SHEClosed.Weighted.field_measurable F hp).comp
        (f:=fun z : Plane => (ω,z)) (measurable_const.prodMk measurable_id)
    have hsub (n : ℕ) : Clock.spaceTime n ≤ Clock.spaceTime (n+1 : ℕ) := by
      rw [strip_box,strip_box]
      unfold box
      exact Measure.prod_mono (Measure.restrict_mono
        (Ioo_subset_Ioo_right (by exact_mod_cast Nat.le_succ n)) le_rfl) le_rfl
    exact ⟨hm,fun n => (hw n).1.mono_measure (hsub n),fun n => (hw n).2.mono_measure (hsub n)⟩
  refine ⟨hv,?_⟩
  intro T hT
  obtain ⟨G,J,Z,M,hG,hstep,hJ,hy,hX⟩ := hs T hT
  refine ⟨G,J,Z,hG,hstep,hJ,hy.congr (fun _ => EventuallyEq.rfl) ?_⟩
  filter_upwards [X_ae T hp (path_rep hv),hX] with ω hw hw'
  have h : X T v ω = deterministic T μ hk + M ω := Lp.ext (hw.trans hw'.symm)
  simp [h]

end SHEUnified.K2

#check SHEUnified.K2.count_shots_of_graph
#print axioms SHEUnified.K2.count_shots_of_graph
#check SHEUnified.K2.count_shots_limit
#print axioms SHEUnified.K2.count_shots_limit
#check SHEUnified.K2.mean_of_raw_rep
#print axioms SHEUnified.K2.mean_of_raw_rep
#check SHEUnified.K2.count_shots_mem
#print axioms SHEUnified.K2.count_shots_mem
#check SHEUnified.K2.count_shots_inputs
#print axioms SHEUnified.K2.count_shots_inputs
