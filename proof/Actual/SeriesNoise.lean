import Actual.SeriesJoined
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight.Series
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace Driven
variable {I : Type} [Countable I]
variable [IsProbabilityMeasure P] (W : WhiteNoise P F)
    {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {J : Filtration ℝ≥0 l} (V : WhiteNoise Q J)
variable {X : Λ → Bundle I} (hx : Measurable X) (hv : ∀ t, jointPast X t ≤ J t)

instance bundleNonempty : Nonempty (Bundle I) := ⟨(fun _ => encode 0,0)⟩

/-- The conditional probability of a past event of the limiting field,
given the entire white noise, depends only on the past white noise.
This version can be evaluated on any other space with that driver. -/
theorem past_probability [F.IsComplete P] (hx : Measurable X) (t : ℝ≥0) {s : Set (Bundle I)}
    (hs : MeasurableSet s) (hp : MeasurableSet[J t] (X ⁻¹' s)) :
    Measurable[F t] (fun ω => (condDistrib X (totalWhite V) Q (totalWhite W ω)).real s) := by
  let g := (X ⁻¹' s).indicator (fun _ => (1:ℝ))
  let k := fun w => (condDistrib X (totalWhite V) Q w).real s
  have hk : Measurable k := ((condDistrib X (totalWhite V) Q).measurable_coe hs).ennreal_toReal
  have he : (fun z => k (totalWhite V z)) =ᵐ[Q] Q[g | V.rawFiltration t] :=
    (condDistrib_ae_eq_condExp (μ:=Q) (total_meas V) hx hs).trans
      (project_future (J.le t) (white_future_le V t) (V.future t) (V.rawFiltration_le t)
        (past_le_all V t) (total_meas V).comap_le (white_split_le V t)
        (measurable_const.indicator hp) ((integrable_const _).indicator (hx hs))).symm
  have hm := (show Measurable[V.rawFiltration t] Q[g | V.rawFiltration t] from
    stronglyMeasurable_condExp.measurable).mono (raw_left V t) le_rfl
  obtain ⟨f,hf,hf'⟩ := hm.exists_eq_measurable_comp
  have hl : MeasurableSet {w | k w = f (leftRecord t w)} :=
    measurableSet_eq_fun hk (hf.comp (left_meas t))
  have h : ∀ᵐ w ∂P.map (totalWhite W), k w = f (leftRecord t w) := by
    rw [total_law W V,ae_map_iff (total_meas V).aemeasurable hl]
    exact he.trans (EventuallyEq.of_eq hf')
  exact (aug_meas (hf.comp (left_known W t))
    ((ae_map_iff (total_meas W).aemeasurable hl).mp h)).mono (aug_filter F t) le_rfl

def familyKernel (X : Λ → Bundle I) : Kernel Ω (Bundle I) :=
  (condDistrib X (totalWhite V) Q).comap (totalWhite W) (total_meas W)

instance family_markov (X : Λ → Bundle I) : IsMarkovKernel (familyKernel W V X) := by
  unfold familyKernel
  infer_instance

abbrev coupled (X : Λ → Bundle I) : Measure (Ω × Bundle I) := P.compProd (familyKernel W V X)

@[instance_reducible] def plain (I : Type) (F : Filtration ℝ≥0 m) (t : ℝ≥0) :=
  (F t).comap (Prod.fst : Ω × Bundle I → Ω) ⊔ jointPast Prod.snd t

theorem plain_le (I : Type) [Countable I] (F : Filtration ℝ≥0 m) (t : ℝ≥0) :
    plain I F t ≤ (inferInstance : MeasurableSpace (Ω × Bundle I)) :=
  sup_le ((MeasurableSpace.comap_mono (F.le t)).trans measurable_fst.comap_le)
    ((past_cont t).measurable.comp measurable_snd).comap_le

include hx hv in
theorem section_meas [F.IsComplete P] (t : ℝ≥0) (A : Set (Ω × Bundle I))
    (ha : MeasurableSet[plain I F t] A) :
    Measurable[F t] (fun ω => familyKernel W V X ω (Prod.mk ω ⁻¹' A)) := by
  refine sup_induction (G:=(F t).comap Prod.fst) (H:=jointPast Prod.snd t)
    (C:=fun S => Measurable[F t] (fun ω => familyKernel W V X ω (Prod.mk ω ⁻¹' S)))
    ?_ ?_ ?_ ?_ A ha
  · simp
  · rintro _ _ ⟨D,hd,rfl⟩ ⟨U,hu,rfl⟩
    let B := past t ⁻¹' U
    have h := past_probability W V hx t ((past_cont t).measurable hu) (hv t _ ⟨U,hu,rfl⟩)
    have hm : Measurable[F t] (fun ω => familyKernel W V X ω B) := by
      convert h.ennreal_ofReal using 1
      funext ω
      exact (ENNReal.ofReal_toReal (measure_ne_top (familyKernel W V X ω) B)).symm
    convert hm.indicator hd using 1
    funext ω
    symm
    by_cases hw : ω ∈ D
    · rw [indicator_of_mem hw]
      congr 1
      ext z
      simp [B,hw]
    rw [indicator_of_notMem hw,show Prod.mk ω ⁻¹' (Prod.fst ⁻¹' D ∩
      (past t ∘ Prod.snd) ⁻¹' U) = ∅ by ext z; simp [hw],measure_empty]
  · intro B hb ih
    have he (ω : Ω) : familyKernel W V X ω (Prod.mk ω ⁻¹' Bᶜ) =
        1 - familyKernel W V X ω (Prod.mk ω ⁻¹' B) := by
      rw [preimage_compl,measure_compl ((plain_le I F t B hb).preimage
        (show Measurable (Prod.mk ω : Bundle I → Ω × Bundle I) from measurable_const.prodMk measurable_id)) (measure_ne_top _ _),measure_univ]
    simp_rw [he]
    exact measurable_const.sub ih
  intro f hd hf ih
  have he (ω : Ω) : familyKernel W V X ω (Prod.mk ω ⁻¹' ⋃ i, f i) =
      ∑' i, familyKernel W V X ω (Prod.mk ω ⁻¹' f i) := by
    rw [preimage_iUnion,measure_iUnion (fun i j hij => (hd hij).preimage _)
      (fun i => (plain_le I F t (f i) (hf i)).preimage (show Measurable (Prod.mk ω : Bundle I → Ω × Bundle I) from measurable_const.prodMk measurable_id))]
  simp_rw [he]
  let : MeasurableSpace Ω := F t
  exact Measurable.tsum ih

end SHEClosed.Actual.Tight.Series
