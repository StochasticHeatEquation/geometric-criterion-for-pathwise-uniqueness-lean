import Actual.ProjectFuture
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace
variable [IsProbabilityMeasure P] (W : WhiteNoise P F)
    {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {J : Filtration ℝ≥0 l} (V : WhiteNoise Q J)

def leftRecord (t : ℝ≥0) (x : NoiseRecord) : NoiseRecord := fun A => x (leftSet A t)
theorem left_meas (t : ℝ≥0) : Measurable (leftRecord t) :=
  Measurable.of_eval fun A => measurable_pi_apply (leftSet A t)

theorem left_preserved {t : ℝ≥0} {A : NoiseSet}
    (ht : ∀ p ∈ A.carrier, p.1 ≤ (t:ℝ)) : leftSet A t = A := by
  cases A
  unfold leftSet
  rw [NoiseSet.mk.injEq]
  exact inter_eq_self_of_subset_left fun x hx => ht x hx

theorem left_known (t : ℝ≥0) : Measurable[F t] (leftRecord t ∘ totalWhite W) :=
  @Measurable.of_eval Ω NoiseSet (fun _ => ℝ) (F t) _ _
    (fun A => W.past t (leftSet A t) (fun _ hx => hx.2))

theorem raw_left (t : ℝ≥0) : W.rawFiltration t ≤
    MeasurableSpace.comap (leftRecord t ∘ totalWhite W) inferInstance := by
  let G := MeasurableSpace.comap (leftRecord t ∘ totalWhite W) inferInstance
  let : MeasurableSpace Ω := m
  have h : Measurable[G] (leftRecord t ∘ totalWhite W) := Measurable.of_comap_le le_rfl
  refine iSup_le fun A => Measurable.comap_le ?_
  change Measurable[G] (W.value A.val)
  exact (show W.value A.val = (fun x : NoiseRecord => x A.val) ∘ (leftRecord t ∘ totalWhite W)
    from by funext ω;simp [leftRecord,totalWhite,left_preserved A.property]) ▸
      (measurable_pi_apply A.val).comp h

theorem white_future_le (t : ℝ≥0) : futureNoise W.value t ≤ m :=
  iSup_le fun A => (W.measurable A.val).comap_le

instance stateNonempty : Nonempty State := ⟨(encode 0,0)⟩

variable {X : Λ → State}

/-- The conditional probability of a past event of the limiting field,
given the entire white noise, depends only on the past white noise.
This version can be evaluated on any other space with that driver. -/
theorem causal [F.IsComplete P] (hx : Measurable X) (t : ℝ≥0) {s : Set State}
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

end SHEClosed.Actual.Tight
