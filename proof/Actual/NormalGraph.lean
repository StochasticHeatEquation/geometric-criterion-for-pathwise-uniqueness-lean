import Actual.GridLaw
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace
variable {R : Ω → ArrayR} (hr : Measurable R) (hl : GridLaw P R)

abbrev RandomL (P : Measure Ω) := Lp ℝ 2 P

include hr in
theorem draw_meas (p : Block) : Measurable (fun ω => draw (R ω) p) := by
  unfold draw readBlock
  exact measurable_const.mul ((measurable_pi_apply _).comp hr)

include hr hl in
theorem draw_lp (p : Block) : MemLp (fun ω => draw (R ω) p) 2 P := by
  have h : P.map (fun ω => draw (R ω) p) = gaussianReal 0 (sq (ind (band p))) := by
    simpa using hl (fun _ : Unit => p) (fun _ => 1)
  have he : MemLp id 2 (P.map (fun ω => draw (R ω) p)) :=
    h.symm ▸ memLp_id_gaussianReal' _ (by norm_num)
  exact he.comp_of_map (draw_meas hr p).aemeasurable

def drawn (p : Block) : RandomL P := (draw_lp hr hl p).toLp _

def graphCell (p : Block) : PlaneL × RandomL P := (ind (band p),drawn hr hl p)

def cellSpan (S : Set Block) := Submodule.span ℝ (graphCell hr hl '' S)

def graphSpace := (cellSpan hr hl univ).topologicalClosure

theorem coe_lin {I : Type} [Fintype I] (f : I → RandomL P) (w : I → ℝ) :
    (⇑(∑ i, w i • f i)) =ᵐ[P] fun ω => ∑ i, w i * f i ω := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => w i • f i),
    ae_all_iff.mpr fun i => Lp.coeFn_smul (w i) (f i)] with ω he hh
  rw [he,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hh i

theorem sum_law {I : Type} [Fintype I] (p : I → Block) (w : I → ℝ) :
    P.map (⇑(∑ i, w i • drawn hr hl (p i))) =
      gaussianReal 0 (sq (∑ i, w i • ind (band (p i)))) := by
  refine (Measure.map_congr ?_).trans (hl p w)
  filter_upwards [coe_lin (fun i => drawn hr hl (p i)) w,
    ae_all_iff.mpr fun i => (draw_lp hr hl (p i)).coeFn_toLp] with ω he hh
  rw [he]
  exact Finset.sum_congr rfl fun i _ => congrArg (w i * ·) (hh i)

theorem span_law {z : PlaneL × RandomL P} (hz : z ∈ cellSpan hr hl univ) :
    P.map (⇑z.2) = gaussianReal 0 (sq z.1) := by
  unfold cellSpan at hz
  rw [image_univ,Finsupp.mem_span_range_iff_exists_finsupp] at hz
  obtain ⟨c,hc⟩ := hz
  rw [← hc,Finsupp.sum,← Finset.sum_coe_sort]
  simp only [Prod.snd_sum,Prod.fst_sum,Prod.smul_snd,Prod.smul_fst,graphCell]
  exact sum_law hr hl (fun i : c.support => i.val) (fun i => c i.val)

end SHEClosed.Actual.Tight
