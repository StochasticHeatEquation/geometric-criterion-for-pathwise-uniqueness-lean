import Actual.SeriesFuture
import Actual.SeriesWhite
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
include hx in
theorem coupled_total :
    (enlarged (coupled W V X)).map
      (fun p => (totalWhite W (old (coupled W V X) p),newState (coupled W V X) p)) =
    Q.map (fun z => (totalWhite V z, X z)) := by
  have he : (coupled W V X).map (fun p => (totalWhite W p.1,p.2)) =
      (P.map (totalWhite W)).compProd (condDistrib X (totalWhite V) Q) :=
    attached_map (total_meas W) _
  rw [total_law W V,compProd_map_condDistrib (total_meas V).aemeasurable hx.aemeasurable] at he
  refine Eq.trans ?_ he
  ext s hs
  rw [Measure.map_apply (show Measurable (fun p =>
      (totalWhite W (old (coupled W V X) p),newState (coupled W V X) p)) from
      (((total_meas W).comp (meas_old _)).prodMk (meas_newState _))) hs,
    Measure.map_apply (show Measurable (fun p : Ω × Bundle I => (totalWhite W p.1,p.2)) from
      (((total_meas W).comp measurable_fst).prodMk measurable_snd)) hs]
  rfl

variable [F.IsComplete P] [F.IsRightContinuous]

theorem coupled_state :
    (enlarged (coupled W V X)).map (fun p =>
      ((newState (coupled W V X) p).1,white (carry_white W V hx hv) p)) =
    Q.map (fun z => ((X z).1,white V z)) := by
  let a : NoiseRecord × Bundle I → Bundle I := fun p => (p.2.1,diagnosticsWhite p.1)
  have ha : Measurable a := measurable_snd.fst.prodMk (diagnostics_meas.comp measurable_fst)
  have he := congrArg (fun M => Measure.map a M) (coupled_total W V hx)
  rw [Measure.map_map ha (show Measurable (fun p =>
      (totalWhite W (old (coupled W V X) p),newState (coupled W V X) p)) from
      (((total_meas W).comp (meas_old _)).prodMk (meas_newState _))),
      Measure.map_map ha ((total_meas V).prodMk hx)] at he
  refine (Measure.map_congr (ae_of_all _ fun z => ?_)).trans (he.trans
    (Measure.map_congr (ae_of_all _ fun z => ?_)))
  · exact Prod.ext rfl (read_total (carry_white W V hx hv) z).symm
  exact Prod.ext rfl (read_total V z)

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    (D : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (M : I → FiniteMeasure ℝ) {j : ℕ → ℕ}
    (hp : ∀ n, 0 < j n) (hj : Tendsto j atTop atTop) (b : Scheme 2)
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
local notation "Vₙ" => (fun n => pack (D n) (atomic δ (hp n)) M b (hp n) (white_range hg hg'))

include hj in
theorem prescribed_series [Nonempty I] :
    ∃ (φ : ℕ → ℕ) (Q : Measure (Ω × Bundle I)) (_ : IsProbabilityMeasure Q)
      (V : WhiteNoise (enlarged Q) (jointFiltration Q F)),
      StrictMono φ ∧ MeasurePreserving (old Q) (enlarged Q) P ∧
      (∀ t, (F t).comap (old Q) ≤ jointFiltration Q F t) ∧
      (∀ A, V.value A = W.value A ∘ old Q) ∧
      TendstoInDistribution (fun n => Vₙ (φ n)) atTop
        (fun z => ((newState Q z).1,white V z)) (fun n => Pn (φ n)) (enlarged Q) := by
  obtain ⟨φ,ν,B,hφ,_,law⟩ := gaussian_series D M hp hj b hg hg'
  let Q := coupled W B (read ν)
  have hv : ∀ t, jointPast (read ν) t ≤ filtration ν t :=
    le_usual (P:=prob ν) (fieldFilter (measurable_read ν))
  let V := carry_white W B (measurable_read ν) hv
  have hm : Measurable (fun z => ((newState Q z).1,white V z)) :=
    (meas_newState Q).fst.prodMk (white_meas V)
  refine ⟨φ,Q,inferInstance,V,hφ,coupled_preserves W B,embed_old Q F,fun _ => rfl,
    law.forall_aemeasurable,hm.aemeasurable,?_⟩
  have he : ((enlarged Q).map (fun z => ((newState Q z).1,white V z))).toProbabilityMeasure =
      ((prob ν).map (fun z => ((read ν z).1,white B z))).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (coupled_state W B (measurable_read ν) hv)
  rw [he]
  exact law.tendsto

end SHEClosed.Actual.Tight.Series
