import Unified.Laplace30.WhiteSource
noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Laplace30.WhiteGrid
open Unified.Theory12
set_option maxHeartbeats 1300000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

variable {W : WhiteNoise P F}

variable {T ξ γ t : ℝ} {μ : FiniteMeasure ℝ}
    {v : Paths.Field Ω} {N : Paths.Process Ω}


/- The tested equations require only a product-a.e. density and
continuity of the Gaussian measure-valued paths. -/
theorem real_density_weak (h : Paths.WeakData P F 2 μ N v) (g : ℝ →ᵇ ℝ) :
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

theorem line_slices_weak (hT : 0 < T) (h : Paths.WeakData P F 2 μ N v)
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
  filter_upwards [hz,real_density_weak h g,ray_integrable_slices hT hu hi]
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

theorem terminal_weak (hT : 0 < T) (h : Paths.WeakData P F 2 μ N v)
    (hi : MemLp (burn T ξ γ (realField v)) 2 (planeNoise P))
    (hl : lineMild W μ T ξ γ (realField v)) (g : ℝ →ᵇ ℝ) :
    Reads W (fun ω => observe g (N T.toNNReal ω) - heatAverage μ T g)
      (weightedBurn (lineTest T g) T ξ γ (realField v)) := by
  obtain ⟨s,hs,he⟩ := approach_time hT (line_slices_weak hT h hi hl g)
  have ht := fun n => (he n).1
  have hm := burn_meas T ξ γ (real_pred h.predictable)
  refine reads_dominated (fun n => (he n).2) ?_
    (((line_meas T g).comp (show Measurable (fun z : ℝ × Ω × ℝ =>
      (z.1,z.2.2)) by fun_prop)).mul hm) (hi.norm.const_mul ‖g‖) ?_ ?_
  · have hc : Continuous (observe g) :=
      FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id g
    filter_upwards [h.gaussian rfl] with ω hw
    exact (((hc.comp hw).comp (show Continuous Real.toNNReal by fun_prop)).continuousAt.tendsto.comp hs).sub
      (heat_average_time μ hT hs ht g)
  · intro n z
    rw [weightedBurn,norm_mul]
    exact mul_le_mul_of_nonneg_right (line_bound _ _ _) (norm_nonneg _)
  · intro z
    exact (line_test_time hs (fun n => (ht n).2) g (z.1,z.2.2)).mul_const _

variable [F.IsRightContinuous] [F.IsComplete P]

theorem gaussian_pair_weak (hT : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {X : Theory12.Lattice Ω} {M : Primitives Ω} (h : ∀ n, CellLaw W μ T ξ γ (X n) (M n))
    (hp : ∀ n, ∀ᵐ ω ∂P, ∀ j, 0 ≤ X n T.toNNReal ω j)
    (hd : Paths.WeakData P F 2 μ N v) (hi : LocallySquareIntegrable P (realField v))
    (hl : LocalLine W μ T ξ γ (realField v)) (g : ℝ →ᵇ ℝ) :
    TendstoInMeasure P (fun n ω => observe g
      (cellMeasure (Nat.succ_pos (n+1)) (X n T.toNNReal ω)))
      atTop (fun ω => observe g (N T.toNNReal ω)) := by
  have hu := real_pred hd.predictable
  obtain ⟨hf,hx,he⟩ := gaussian_field_limit hT hξ hg hg' h hu hi hl
  have hm : Measurable (fun z : ℝ × Ω × ℝ => (z.1,z.2.2)) := by fun_prop
  have hb := burn_L2 hξ hg hg' hf
  exact reads_limit ((factor_limit μ hT g).comp (tendsto_add_atTop_nat 2))
    (fun n => grid_test_read (h n) hT (hp n) g)
    (terminal_weak hT hd hb (unstop_line hT hξ hg hg' hu hf hl) g)
    (test_varying_succ T g hm hb (fun n => site_moment (h n) (Nat.succ_pos _))
      (burn_limit hξ hg hg' hf hx he))


end Unified.Laplace30.WhiteGrid
