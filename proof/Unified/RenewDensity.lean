import Unified.RenewDensityBorel
import Unified.BridgeLimitPath

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Paths
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {X : Paths.Process Ω} {u : Paths.Field Ω} {α : ℝ}
    {μ : FiniteMeasure ℝ}

private theorem joint_test (hm : ∀ t, Measurable (X t))
    (hc : ∀ ω, IsCadlag (fun t => X t ω)) (f : BoundedContinuousFunction ℝ ℝ≥0)
    (hb : ∀ x, f x ≤ 1) :
    Measurable (fun p : ℝ≥0 × Ω => ∫⁻ x, (f x : ℝ≥0∞) ∂(X p.1 p.2 : Measure ℝ)) := by
  let L := fun ν : FiniteMeasure ℝ => ∫⁻ x, (f x : ℝ≥0∞) ∂(ν : Measure ℝ)
  have hn (ν : FiniteMeasure ℝ) : L ν ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono
      (f := fun x => (f x : ℝ≥0∞)) (g := fun _ => (1:ℝ≥0∞))
      (fun x => by dsimp; exact_mod_cast hb x))
    simp
  have hL : Measurable L :=
    (Measure.measurable_lintegral f.continuous.measurable.coe_nnreal_ennreal).comp
      measurable_subtypeVal
  have hC : Continuous (fun ν => (L ν).toReal) := continuous_iff_continuousAt.mpr
    (fun ν => (ENNReal.continuousAt_toReal (hn ν)).comp
      (FiniteMeasure.continuous_lintegral_boundedContinuousFunction f).continuousAt)
  have hj := BridgeLimit.joint_of_right (I := fun t ω => (L (X t ω)).toReal)
    (fun t => (hL.comp (hm t)).ennreal_toReal)
    (fun ω => ((hc ω).continuous_comp hC).isRightContinuous)
  have he : (fun p : ℝ≥0 × Ω => L (X p.1 p.2)) =
      fun p => ENNReal.ofReal (L (X p.1 p.2)).toReal :=
    funext fun _ => (ENNReal.ofReal_toReal (hn _)).symm
  exact he.symm ▸ hj.ennreal_ofReal

theorem joint_path (hm : ∀ t, Measurable (X t))
    (hc : ∀ ω, IsCadlag (fun t => X t ω)) :
    Measurable (Function.uncurry X) := by
  have hcl (s : Set ℝ) (hs : IsClosed s) :
      Measurable (fun p : ℝ≥0 × Ω => (X p.1 p.2 : Measure ℝ) s) := by
    have hp (n : ℕ) : (0:ℝ) < 1 / (n+1) := by positivity
    exact measurable_of_tendsto_metrizable (fun n => joint_test hm hc
      (thickenedIndicator (hp n) s) (thickenedIndicator_le_one _ _))
      (tendsto_pi_nhds.mpr fun z => tendsto_lintegral_thickenedIndicator_of_isClosed
        (X z.1 z.2 : Measure ℝ) hs (δs := fun n => (1:ℝ)/(n+1)) hp tendsto_one_div_add_atTop_nhds_zero_nat)
  have hm' : Measurable (fun p : ℝ≥0 × Ω => (X p.1 p.2 : Measure ℝ)) :=
    Measurable.measure_of_isPiSystem (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed)
      isPiSystem_isClosed hcl (hcl univ isClosed_univ)
  exact hm'.subtype_mk

theorem path_version (hm : ∀ t, Measurable (X t))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) :
    ∃ Y : Process Ω, Measurable (Function.uncurry Y) ∧ ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  obtain ⟨N,hs,hn,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  let Y (t : ℝ≥0) := Nᶜ.indicator (X t)
  have hY (ω) : IsCadlag (fun t => Y t ω) := by
    by_cases hw : ω ∈ Nᶜ
    · simp only [Y,indicator_of_mem hw]
      exact of_not_not (fun h => hw (hs h))
    · simp only [Y,indicator_of_notMem hw]
      exact IsCadlag.const
  refine ⟨Y,joint_path (fun t => (hm t).indicator hn.compl) hY,?_⟩
  have hn' : Nᶜ ∈ ae P := mem_ae_iff.mpr (by simpa using h0)
  filter_upwards [hn'] with ω hw t
  exact (indicator_of_mem hw _).symm

variable [SFinite P]

/-- The deterministic-time regularity clause yields a joint statement after passing
to a jointly measurable version indistinguishable from the given process. -/
theorem joint_density (h : PathData P F α μ X u) :
    ∀ᵐ z ∂P.prod (volume.restrict (Ioi (0:ℝ))), X z.2.toNNReal z.1 ∈ regularMeasures := by
  obtain ⟨Y,hm,he⟩ := path_version (fun t => (h.adapted t).mono (F.le _) le_rfl) h.cadlag
  have hY : ∀ᵐ z ∂(volume.restrict (Ioi (0:ℝ))).prod P, Y z.1.toNNReal z.2 ∈ regularMeasures := by
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
    · exact (hm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
        measurable_regularMeasures
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    obtain ⟨v,_,hv⟩ := h.fixed t.toNNReal (Real.toNNReal_pos.mpr ht)
    filter_upwards [he,hv] with ω heω hvω
    rw [← heω]
    exact ⟨v ω,hvω⟩
  filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae hY,
    Measure.quasiMeasurePreserving_fst.ae he] with z hz hez
  rw [hez]
  exact hz

theorem delay_regular (h : PathData P F α μ X u) (hm : Measurable τ) :
    ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ ω ∂P,
      X (τ ω+s.toNNReal) ω ∈ regularMeasures := by
  have hh := joint_density h
  have he : P.prod (volume.restrict (Ioi (0:ℝ))) =
      (P.prod volume).restrict (univ ×ˢ Ioi (0:ℝ)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have ht : ∀ᵐ z ∂P.prod (volume.restrict (Ioi (0:ℝ))),
      X (τ z.1 + z.2.toNNReal) z.1 ∈ regularMeasures := by
    rw [he,ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)] at hh ⊢
    filter_upwards [(time_translate hm (P := P)).quasiMeasurePreserving.ae hh] with z hz
    intro hs
    have hp : 0 < z.2 := hs.2
    have h' := hz ⟨mem_univ _,show 0 < (τ z.1:ℝ)+z.2 from add_pos_of_nonneg_of_pos
      (τ z.1).val_nonneg hp⟩
    change X ((τ z.1:ℝ)+z.2).toNNReal z.1 ∈ regularMeasures at h'
    rwa [Real.toNNReal_add (show 0 ≤ (τ z.1:ℝ) from (τ z.1).val_nonneg) hp.le,Real.toNNReal_coe] at h'
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae ht)

/-- Time and measure observed jointly over positive Lebesgue time. -/
def observation (X : Process Ω) (z : Ω × ℝ) := (z.2,X z.2.toNNReal z.1)

omit [SFinite P] in
theorem observation_meas (h : PathData P F α μ X u) :
    AEMeasurable (observation X) (P.prod (volume.restrict (Ioi (0:ℝ)))) := by
  obtain ⟨Y,hm,he⟩ := path_version (fun t => (h.adapted t).mono (F.le _) le_rfl) h.cadlag
  refine ⟨observation Y,measurable_snd.prodMk (hm.comp
    ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)),?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with z hz
  exact Prod.ext rfl (hz _)

omit [SFinite P] in
private theorem observation_at (h : PathData P F α μ X u) (hm : Measurable τ) :
    AEMeasurable (fun ω => ((τ ω:ℝ),X (τ ω) ω)) P := by
  obtain ⟨Y,hy,he⟩ := path_version (fun t => (h.adapted t).mono (F.le _) le_rfl) h.cadlag
  refine ⟨fun ω => ((τ ω:ℝ),Y (τ ω) ω), hm.coe_nnreal_real.prodMk
    (hy.comp (hm.prodMk measurable_id)),?_⟩
  filter_upwards [he] with ω hω
  exact Prod.ext rfl (hω _)

/-- A measurable random observation time is sufficient if the joint law of the
time and observed measure is dominated by that of the original evaluation. -/
theorem density_of_dominated (h : PathData P F α μ X u) (hm : Measurable τ)
    (hd : P.map (fun ω => ((τ ω:ℝ),X (τ ω) ω)) ≪
      (P.prod (volume.restrict (Ioi (0:ℝ)))).map (observation X)) :
    ∃ v : Ω → ℝ → ℝ≥0, (∀ x, Measurable fun ω => v ω x) ∧
      ∀ᵐ ω ∂P, Continuous (v ω) ∧ (X (τ ω) ω : Measure ℝ) = densityMeasure (v ω) := by
  have hs : MeasurableSet {z : ℝ × FiniteMeasure ℝ | z.2 ∈ regularMeasures} :=
    measurable_snd measurable_regularMeasures
  have he : ∀ᵐ ω ∂P, X (τ ω) ω ∈ regularMeasures :=
    (ae_map_iff (observation_at h hm) (p := fun z => z.2 ∈ regularMeasures) hs).mp
      (hd.ae_le ((ae_map_iff (observation_meas h) (p := fun z => z.2 ∈ regularMeasures) hs).mpr
        (joint_density h)))
  obtain ⟨Y,hy,he'⟩ := path_version (fun t => (h.adapted t).mono (F.le _) le_rfl) h.cadlag
  refine ⟨fun ω => recoveredProfile (Y (τ ω) ω),fun x => (ContinuousMap.measurable_eval x).comp
    (measurable_recover.comp (hy.comp (hm.prodMk measurable_id))),?_⟩
  filter_upwards [he,he'] with ω hω hω'
  rw [← hω']
  exact ⟨(recoveredProfile _).continuous,recover_spec hω⟩


/-- The almost-every-delay result also holds for measurable finite shifts,
without a stopping assumption. The exceptional delay set may depend on the shift. -/
theorem delay_density_measurable (h : PathData P F α μ X u) (hm : Measurable τ) :
    ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), ∃ v : Ω → ℝ → ℝ≥0,
      (∀ x, Measurable fun ω => v ω x) ∧
      ∀ᵐ ω ∂P, Continuous (v ω) ∧ (X (τ ω+s.toNNReal) ω : Measure ℝ) = densityMeasure (v ω) := by
  obtain ⟨Y,hy,he⟩ := path_version (fun t => (h.adapted t).mono (F.le _) le_rfl) h.cadlag
  filter_upwards [delay_regular h hm] with s hs
  refine ⟨fun ω => recoveredProfile (Y (τ ω+s.toNNReal) ω),fun x => (ContinuousMap.measurable_eval x).comp
    (measurable_recover.comp (hy.comp ((hm.add measurable_const).prodMk measurable_id))),?_⟩
  filter_upwards [hs,he] with ω hω hω'
  rw [← hω']
  exact ⟨(recoveredProfile _).continuous,recover_spec hω⟩

theorem delay_density
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (h : PathData P F α μ X u) :
    ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), ∃ v : Ω → ℝ → ℝ≥0,
      (∀ x, Measurable fun ω => v ω x) ∧
      ∀ᵐ ω ∂P, Continuous (v ω) ∧ (X (τ ω+s.toNNReal) ω : Measure ℝ) = densityMeasure (v ω) := by
  exact delay_density_measurable h ((initial_measurable hτ).mono ((filtration hτ).le _) le_rfl)

end Unified.Shift
