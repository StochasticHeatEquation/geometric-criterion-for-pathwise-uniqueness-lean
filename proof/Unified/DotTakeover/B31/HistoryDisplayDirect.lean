import Actual.Display

open Filter Set MeasureTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group11.Fibre.Decode
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace TopologicalSpace

theorem display_meas_direct :
    Measurable (fun p : (Space × ℝ) × ℝ => display id p.1.2.toNNReal p.1.1 p.2) := by
  let T := (Space × ℝ) × ℝ
  let f : ℕ → T → ℝ := fun n p => simple n n n (realRead read p.1.1) (p.1.2.toNNReal,p.2)
  change Measurable (fun p : T => (limsup (fun n => f n p) atTop).toNNReal)
  apply measurable_real_toNNReal.comp
  apply Measurable.limsup
  intro n
  unfold f simple
  apply Finset.measurable_sum
  intro c hc
  let O : T → ℝ := fun p => observe n c p.1.1
  let g : T → Plane := fun p => ((p.1.2.toNNReal : ℝ),p.2)
  have hO : Measurable O := (observe_cont (fits hc).1 n).measurable.comp
    (measurable_fst.comp measurable_fst)
  have hNN : Measurable (fun p : T => p.1.2.toNNReal) :=
    measurable_real_toNNReal.comp (measurable_snd.comp measurable_fst)
  have hR : Measurable (fun p : T => (p.1.2.toNNReal : ℝ)) :=
    NNReal.continuous_coe.measurable.comp hNN
  have hg : Measurable g := hR.prodMk measurable_snd
  exact hO.indicator ((tile_meas n c).preimage hg)

end SHEUnified.Group11.Fibre.Decode
#print axioms SHEUnified.Group11.Fibre.Decode.display_meas_direct
