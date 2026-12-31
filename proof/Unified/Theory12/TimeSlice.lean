import Unified.Theory12.HeatSlice

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

variable {W : WhiteNoise P F}

variable {T ξ γ t : ℝ} {μ : FiniteMeasure ℝ}
    {v : Paths.Field Ω} {N : Paths.Process Ω}

def realField (v : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) (x : ℝ) := (v t ω x : ℝ)

omit [IsProbabilityMeasure P] in
theorem real_pred (h : Paths.PredictableField F.predictable v) :
    PredictableField F (realField v) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => v p.1.1 p.1.2 p.2) := h
  exact NNReal.continuous_coe.measurable.comp hm

theorem real_density (h : Paths.PathData P F 2 μ N v) (g : ℝ →ᵇ ℝ) :
    ∀ᵐ t : ℝ ∂volume, 0 < t → ∀ᵐ ω ∂P,
      Integrable (fun x => realField v t.toNNReal ω x * g x) ∧
      observe g (N t.toNNReal ω) = ∫ x, realField v t.toNNReal ω x * g x := by
  have ha := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h.leftDensity)
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp ha] with s hs
  intro hs'
  filter_upwards [hs hs',h.gaussian rfl] with ω hw hc
  have hd : (N s.toNNReal ω : Measure ℝ) = Paths.densityMeasure (v s.toNNReal ω) := by
    have he : (fun t => N t ω).leftLim s.toNNReal = N s.toNNReal ω :=
      (hc.continuousWithinAt (s := Set.Iic s.toNNReal)).leftLim_eq
    rw [← he]
    exact hw
  have hm : Measurable (v s.toNNReal ω) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hv : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => v p.1.1 p.1.2 p.2) := h.predictable
    exact hv.comp ((measurable_const (a := (s.toNNReal,ω))).prodMk measurable_id)
  have hi : Integrable (fun x => g x) (N s.toNNReal ω : Measure ℝ) :=
    (integrable_const ‖g‖).mono' g.continuous.aestronglyMeasurable (ae_of_all _ g.norm_coe_le_norm)
  rw [hd] at hi
  unfold observe
  rw [hd,Paths.densityMeasure,integral_withDensity_eq_integral_smul hm]
  simpa only [realField,NNReal.smul_def,smul_eq_mul,and_true] using
    (integrable_withDensity_iff_integrable_smul hm).mp hi

theorem ray_integrable_slices (hT : 0 < T) (hu : PredictableField F (realField v))
    (hi : MemLp (burn T ξ γ (realField v)) 2 (planeNoise P)) :
    ∀ᵐ t : ℝ ∂volume, Integrable
      (fun p : ℝ × ℝ × Ω × ℝ => (ray T ξ γ (realField v) (t,p.1) p.2)^2)
        (volume.prod (planeNoise P)) := by
  have hh := free_rows hT measurable_fst measurable_snd.snd (burn_meas T ξ γ hu) hi
  exact ((MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ)
      (planeNoise P))).integrable_comp_of_integrable hh.2.swap).prod_right_ae

omit [IsProbabilityMeasure P] in
theorem slice_start_meas (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Measurable (fun x : ℝ => lineStart μ (t,x)) := by
  have hq : Measurable (fun z : ℝ × ℝ => heatKernel t (z.1-z.2)) :=
    heat_joint measurable_const measurable_fst measurable_snd
  exact (hq.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

omit [IsProbabilityMeasure P] in
theorem slice_frame_meas (hu : PredictableField F (realField v)) (t T : ℝ) :
    Measurable (fun p : ℝ × Ω => row (frame T (realField v)) (t,p.1) p.2) := by
  have hf : Measurable (frame T (realField v)) := (window_pred T hu).measurable_zeroExtend
  exact hf.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))

omit [IsProbabilityMeasure P] in
theorem slice_ray_meas (ht : t ∈ Set.Ioo 0 T) (hu : PredictableField F (realField v))
    (ξ γ : ℝ) :
    Measurable (fun p : ℝ × ℝ × Ω × ℝ => ray T ξ γ (realField v) (t,p.1) p.2) := by
  simp_rw [ray_formula ht]
  refine Measurable.mul ?_ ((burn_meas T ξ γ hu).comp measurable_snd)
  exact Measurable.ite (measurableSet_lt measurable_snd.fst measurable_const)
    (heat_joint (measurable_const.sub measurable_snd.fst) measurable_fst
      measurable_snd.snd.snd) measurable_const

theorem slice_ray_weight {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (_hf : Measurable f) (hi : Integrable (fun z => f z ^ 2) ν)
    (g : ℝ →ᵇ ℝ) {q : α → ℝ} (hq : Measurable q) :
    Integrable (fun z => (g (q z) * f z)^2) ν := by
  simp_rw [mul_pow]
  exact hi.bdd_mul ((g.continuous.measurable.comp hq).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun z => by
      simpa only [norm_pow] using pow_le_pow_left₀ (norm_nonneg _) (g.norm_coe_le_norm (q z)) 2)

set_option maxHeartbeats 400000 in
theorem line_slices (hT : 0 < T) (h : Paths.PathData P F 2 μ N v)
    (hi : MemLp (burn T ξ γ (realField v)) 2 (planeNoise P))
    (hl : lineMild W μ T ξ γ (realField v)) (g : ℝ →ᵇ ℝ) :
    ∀ᵐ t : ℝ ∂volume, t ∈ Set.Ioo 0 T →
      Reads W (fun ω => observe g (N t.toNNReal ω) - heatAverage μ t g)
        (weightedBurn (lineTest t g) T ξ γ (realField v)) := by
  let u := realField v
  have hu := real_pred h.predictable
  have hz : ∀ᵐ t : ℝ ∂volume, ∀ᵐ x : ℝ ∂volume, (t,x) ∈ slab T →
      Reads W (fun ω => row (frame T u) (t,x) ω - lineStart μ (t,x)) (ray T ξ γ u (t,x)) :=
    Measure.ae_ae_of_ae_prod hl
  filter_upwards [hz,real_density h g,ray_integrable_slices hT hu hi]
    with t ht hd ha
  intro ht'
  let X (x : ℝ) (ω : Ω) := g x * (row (frame T u) (t,x) ω - lineStart μ (t,x))
  let H (x : ℝ) (z : ℝ × Ω × ℝ) := g x * ray T ξ γ u (t,x) z
  have hg : ∀ᵐ x ∂volume, Reads W (X x) (H x) :=
    ht.mono fun x hx => reads_scale _ (hx ⟨ht',Set.mem_univ _⟩)
  have hx : Measurable (Function.uncurry X) :=
    (g.continuous.measurable.comp measurable_fst).mul
      ((slice_frame_meas hu t T).sub ((slice_start_meas μ t).comp measurable_fst))
  have hm := slice_ray_meas ht' hu ξ γ
  have hh : Measurable (Function.uncurry H) := (g.continuous.measurable.comp measurable_fst).mul hm
  have hj := slice_ray_weight hm ha g measurable_fst
  obtain ⟨hs,he⟩ := start_average (μ := (μ : Measure ℝ)) ht'.1 g
  have eq (x : ℝ) (ω : Ω) : X x ω = u t.toNNReal ω x * g x - lineStart μ (t,x) * g x := by
    simp only [X,row,frame_value,ite_eq_left ht',mul_comm,sub_mul]
  have hy : ∀ᵐ ω ∂P, Integrable (fun x => X x ω) := by
    simp_rw [eq]
    exact (hd ht'.1).mono fun _ hw => hw.1.sub hs
  have hr := ray_average ht' ξ γ u g
  refine reads_congr (reads_space (X := X) (H := H) hg hx hh hj hy (fun z => (hr z).1)
    (hi.norm.const_mul ‖g‖) (fun z => (hr z).2.1)) ?_
    (ae_of_all _ fun z => (hr z).2.2.symm)
  filter_upwards [hd ht'.1] with ω hw
  simp_rw [eq]
  rw [integral_sub hw.1 hs,he,hw.2]

end Unified.Theory12
