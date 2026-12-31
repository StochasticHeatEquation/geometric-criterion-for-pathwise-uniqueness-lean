import Actual.NormalGraph
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace
variable [IsProbabilityMeasure P] {R : Ω → ArrayR} (hr : Measurable R) (hl : GridLaw P R)

set_option maxHeartbeats 500000 in
theorem graph_law {z : PlaneL × RandomL P} (hz : z ∈ graphSpace hr hl) :
    P.map (⇑z.2) = gaussianReal 0 (sq z.1) := by
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp
    (show z ∈ closure (cellSpan hr hl univ : Set (PlaneL × RandomL P)) from hz)
  have ht' := tendstoInMeasure_of_tendsto_Lp ht.snd_nhds
  have hd := ht'.tendstoInDistribution (fun n => (Lp.aestronglyMeasurable (x n).2).aemeasurable)
  apply Measure.ext_of_charFun
  funext t
  apply tendsto_nhds_unique (hd.tendsto_charFun t)
  have hc : Continuous (fun f : PlaneL => charFun (gaussianReal 0 (sq f)) t) := by
    simp only [gauss_scale]
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_norm.pow 2)).neg.mul continuous_const)
  refine (hc.continuousAt.tendsto.comp ht.fst_nhds).congr' (Eventually.of_forall fun n => ?_)
  exact (congrArg (fun ν => charFun ν t) (span_law hr hl (hx n))).symm

omit [IsProbabilityMeasure P] in
theorem graph_norm {z : PlaneL × RandomL P}
    (hz : P.map (⇑z.2) = gaussianReal 0 (sq z.1)) : ‖z.2‖ = ‖z.1‖ := by
  let f := ⇑z.2
  have hm : AEMeasurable f P := (Lp.aestronglyMeasurable z.2).aemeasurable
  have he : (∫ ω, f ω ∂P) = 0 := by
    rw [← integral_map (f:=fun x : ℝ => x) hm measurable_id.aestronglyMeasurable,
      show P.map f = gaussianReal 0 (sq z.1) from hz,integral_id_gaussianReal]
  have hv := variance_id_map hm
  rw [show P.map f = gaussianReal 0 (sq z.1) from hz,variance_id_gaussianReal,
    variance_eq_integral hm,he] at hv
  have h2 : ‖z.2‖^2 = ‖z.1‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [Real.inner_apply,sub_zero,sq,f,pow_two] at hv ⊢
    exact hv.symm
  nlinarith [norm_nonneg z.1,norm_nonneg z.2]

theorem graph_dist {x y : PlaneL × RandomL P} (hx : x ∈ graphSpace hr hl)
    (hy : y ∈ graphSpace hr hl) : dist x.2 y.2 = dist x.1 y.1 := by
  rw [dist_eq_norm,dist_eq_norm]
  exact graph_norm (z:=x-y) (graph_law hr hl ((graphSpace hr hl).sub_mem hx hy))

omit [IsProbabilityMeasure P] in
theorem cell_le (S : Set Block) : cellSpan hr hl S ≤ graphSpace hr hl :=
  le_trans (Submodule.span_mono (image_mono (subset_univ _))) (Submodule.le_topologicalClosure _)

include hr hl in
theorem extend_graph {f : PlaneL} {S : Set Block}
    (h : f ∈ closure (Submodule.span ℝ ((ind ∘ band) '' S) : Set PlaneL)) :
    ∃ g : RandomL P, (f,g) ∈ (cellSpan hr hl S).topologicalClosure := by
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp h
  have hx' (n : ℕ) : x n ∈ Submodule.map (LinearMap.fst ℝ PlaneL (RandomL P)) (cellSpan hr hl S) := by
    unfold cellSpan
    rw [Submodule.map_span,image_image]
    exact hx n
  choose z hz he using fun n => Submodule.mem_map.mp (hx' n)
  have ht' : Tendsto (fun n => (z n).1) atTop (𝓝 f) := ht.congr'
    (Eventually.of_forall fun n => (he n).symm)
  have hc : CauchySeq (fun n => (z n).2) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht'.cauchySeq ε hε
    exact ⟨N,fun i hi j hj => (graph_dist hr hl (cell_le hr hl S (hz i))
      (cell_le hr hl S (hz j))).trans_lt (hN i hi j hj)⟩
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨g,mem_closure_iff_seq_limit.mpr ⟨z,hz,ht'.prodMk_nhds hg⟩⟩

end SHEClosed.Actual.Tight
