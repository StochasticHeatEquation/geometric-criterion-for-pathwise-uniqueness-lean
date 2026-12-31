import Actual.GraphMeas
import Actual.GridDense
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace
variable [IsProbabilityMeasure P] {R : Ω → ArrayR} (hr : Measurable R) (hl : GridLaw P R)

def generatedWhite (A : NoiseSet) : RandomL P :=
  (extend_graph hr hl (grid_dense A)).choose

theorem white_span (A : NoiseSet) :
    (ind A,generatedWhite hr hl A) ∈ (cellSpan hr hl (withinTime A)).topologicalClosure :=
  (extend_graph hr hl (grid_dense A)).choose_spec

theorem white_graph (A : NoiseSet) :
    (ind A,generatedWhite hr hl A) ∈ graphSpace hr hl := by
  exact Submodule.topologicalClosure_mono (show cellSpan hr hl (withinTime A) ≤ cellSpan hr hl univ
    from Submodule.span_mono (image_mono (subset_univ _))) (white_span hr hl A)

theorem white_finite (n : ℕ) (A : Fin n → NoiseSet) (c : Fin n → ℝ) :
    ∃ v : ℝ≥0, (v:ℝ) = ∑ i, ∑ j, c i * c j * volume.real ((A i).carrier ∩ (A j).carrier) ∧
      P.map (fun ω => ∑ i, c i * generatedWhite hr hl (A i) ω) = gaussianReal 0 v := by
  let z := ∑ i, c i • (ind (A i),generatedWhite hr hl (A i))
  have hz : z ∈ graphSpace hr hl :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (white_graph hr hl _)
  have he : z.1 = ∑ i, c i • ind (A i) := by simp only [z,Prod.fst_sum,Prod.smul_fst]
  refine ⟨sq z.1,?_,(Measure.map_congr ?_).trans (graph_law hr hl hz)⟩
  · rw [he]
    exact ind_cov A c
  simp only [z,Prod.snd_sum,Prod.smul_snd]
  exact (coe_lin (fun i => generatedWhite hr hl (A i)) c).symm

theorem white_back (p : Block) :
    ⇑(generatedWhite hr hl (band p)) =ᵐ[P] fun ω => draw (R ω) p := by
  have h : graphCell hr hl p ∈ graphSpace hr hl :=
    cell_le hr hl univ (Submodule.subset_span ⟨p,mem_univ _,rfl⟩)
  have he : generatedWhite hr hl (band p) = drawn hr hl p := dist_eq_zero.mp
    ((graph_dist hr hl (white_graph hr hl (band p)) h).trans (dist_self _))
  rw [he]
  exact (draw_lp hr hl p).coeFn_toLp

theorem band_rect {i : ℕ} {c : Node} (hc : 2 ≤ c.1) :
    (cell i c).rectangle (start i c) (stop i c) = band ⟨(i,c),hc⟩ := by
  unfold SpatialCell.rectangle band
  rw [NoiseSet.mk.injEq,start_eq hc,stop_eq hc]
  rfl

theorem block_normal {i : ℕ} {c : Node} (hc : 2 ≤ c.1) :
    ∀ᵐ ω ∂P, Real.sqrt 2 * generatedWhite hr hl
      ((cell i c).rectangle (start i c) (stop i c)) ω = R ω (address i c) := by
  rw [band_rect hc]
  filter_upwards [white_back hr hl ⟨(i,c),hc⟩] with ω hw
  rw [hw,draw,mul_inv_cancel_left₀ (by positivity)]
  rfl

end SHEClosed.Actual.Tight
