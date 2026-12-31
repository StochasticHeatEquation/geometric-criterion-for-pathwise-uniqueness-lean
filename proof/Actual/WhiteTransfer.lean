import Actual.CarryWhite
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
variable {X : Λ → State} (hx : Measurable X) (hv : ∀ t, now X t ≤ J t)

include hx in
theorem coupled_total :
    (extended (coupled W V X)).map
      (fun p => (totalWhite W (outcome (coupled W V X) p),added (coupled W V X) p)) =
    Q.map (fun z => (totalWhite V z, X z)) := by
  have he : (coupled W V X).map (fun p => (totalWhite W p.1,p.2)) =
      (P.map (totalWhite W)).compProd (condDistrib X (totalWhite V) Q) :=
    attached_map (total_meas W) _
  rw [total_law W V,compProd_map_condDistrib (total_meas V).aemeasurable hx.aemeasurable] at he
  refine Eq.trans ?_ he
  ext s hs
  rw [Measure.map_apply (show Measurable (fun p =>
      (totalWhite W (outcome (coupled W V X) p),added (coupled W V X) p)) from
      (((total_meas W).comp (meas_outcome _)).prodMk (meas_added _))) hs,
    Measure.map_apply (show Measurable (fun p : Ω × State => (totalWhite W p.1,p.2)) from
      (((total_meas W).comp measurable_fst).prodMk measurable_snd)) hs]
  rfl

def diagnosticsWhite (w : NoiseRecord) :=
  coordinates (fun i c (_ : Unit) => Real.sqrt 2 * w ((cell i c).rectangle (start i c) (stop i c))) ()

theorem diagnostics_meas : Measurable diagnosticsWhite := by
  have h : Measurable (coordinates (fun i c (w : NoiseRecord) =>
      Real.sqrt 2 * w ((cell i c).rectangle (start i c) (stop i c)))) :=
    coordinates_meas fun i c _ => measurable_const.mul (measurable_pi_apply _)
  have he : diagnosticsWhite = coordinates (fun i c (w : NoiseRecord) =>
      Real.sqrt 2 * w ((cell i c).rectangle (start i c) (stop i c))) := by
    funext w q
    unfold diagnosticsWhite coordinates
    cases Encodable.decode (α:=ℕ × Node) q <;> rfl
  rw [he]
  exact h

theorem read_total (ω : Ω) : diagnosticsWhite (totalWhite W ω) = white W ω := by
  funext q
  unfold diagnosticsWhite white coordinates
  cases Encodable.decode (α:=ℕ × Node) q <;> rfl

variable [F.IsComplete P] [F.IsRightContinuous]

theorem coupled_state :
    (extended (coupled W V X)).map (fun p =>
      ((added (coupled W V X) p).1,white (carry_white W V hx hv) p)) =
    Q.map (fun z => ((X z).1,white V z)) := by
  let a : NoiseRecord × State → State := fun p => (p.2.1,diagnosticsWhite p.1)
  have ha : Measurable a := measurable_snd.fst.prodMk (diagnostics_meas.comp measurable_fst)
  have he := congrArg (fun M => Measure.map a M) (coupled_total W V hx)
  rw [Measure.map_map ha (show Measurable (fun p =>
      (totalWhite W (outcome (coupled W V X) p),added (coupled W V X) p)) from
      (((total_meas W).comp (meas_outcome _)).prodMk (meas_added _))),
      Measure.map_map ha ((total_meas V).prodMk hx)] at he
  refine (Measure.map_congr (ae_of_all _ fun z => ?_)).trans (he.trans
    (Measure.map_congr (ae_of_all _ fun z => ?_)))
  · exact Prod.ext rfl (read_total (carry_white W V hx hv) z).symm
  exact Prod.ext rfl (read_total V z)

end SHEClosed.Actual.Tight
