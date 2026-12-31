import Unified.Theory15.Tuple

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Theory15
open Shift Resolve Stable

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {τ : Ω → ℝ≥0}
  {K : ℝ≥0 → Kernel State State} [∀ t, IsMarkovKernel (K t)]
  {n : ℕ} {B : Set Ω}

/-- The law of a sample on every past event. This form includes null
events and does not require a regular version on the trajectory space. -/
structure StoppedSample (P : Measure Ω) (X : Paths.Process Ω)
    (K : ℝ≥0 → Kernel State State)
    (hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) (d : Fin n → ℝ≥0) : Prop where
  start : Measurable[hτ.measurableSpace] (Shift.state τ X)
  read : Measurable (sampleAfter X n d τ)
  law : ∀ B, MeasurableSet[hτ.measurableSpace] B →
    (P.restrict B).map (sampleAfter X n d τ) =
      sampleKernel K n d ∘ₘ (P.restrict B).map (Shift.state τ X)

variable {hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))}

theorem StoppedSample.keep_start {d : Fin n → ℝ≥0} (h : StoppedSample P X K hτ d)
    (hb : MeasurableSet[hτ.measurableSpace] B) :
    (P.restrict B).map (fun w => (Shift.state τ X w,sampleAfter X n d τ w)) =
      (P.restrict B).map (Shift.state τ X) ⊗ₘ sampleKernel K n d := by
  have ms := h.start.mono hτ.measurableSpace_le le_rfl
  apply Measure.ext_prod
  intro A D ha hd
  have eq := congrArg (fun ν : Measure (Fin n → State) => ν D)
    (h.law (Shift.state τ X ⁻¹' A ∩ B) ((h.start ha).inter hb))
  rw [Measure.map_apply (ms.prodMk h.read) (ha.prod hd),mk_preimage_prod,
    Measure.restrict_apply ((ms ha).inter (h.read hd)),inter_right_comm,
    Measure.compProd_apply_prod ha hd,
    setLIntegral_map ha ((sampleKernel K n d).measurable_coe hd) ms,
    Measure.restrict_restrict (ms ha)]
  rw [Measure.map_apply h.read hd,Measure.restrict_apply (h.read hd),
    Measure.bind_apply hd (sampleKernel K n d).aemeasurable,
    lintegral_map ((sampleKernel K n d).measurable_coe hd) ms] at eq
  rw [inter_comm (Shift.state τ X ⁻¹' A ∩ B)]
  exact eq

theorem stopped_sample [F.IsComplete P] {α : ℝ} {ξ : Ω → State} {u : Paths.Field Ω}
    (hp : RandomPaths P F α ξ X u)
    (tr : ∀ t, Transition P F X t (K t))
    (stop : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) (d : Fin n → ℝ≥0) :
    StoppedSample P X K stop d := by
  induction n generalizing τ with
  | zero =>
    have ms : Measurable[stop.measurableSpace] (Shift.state τ X) :=
      read_stopping stop hp.adapted hp.cadlag
    refine ⟨ms,measurable_const,fun B _ => ?_⟩
    rw [sampleKernel,Measure.deterministic_comp_eq_map,Measure.map_map
      measurable_const (ms.mono stop.measurableSpace_le le_rfl)]
    rfl
  | succ n ih =>
    let σ := fun w => τ w + d 0
    let e := fun i : Fin n => d i.succ
    have hs : IsStoppingTime F (fun w => (σ w : WithTop ℝ≥0)) := stopping stop (d 0)
    have tail := ih (τ := σ) hs e
    have mx := tail.start.mono hs.measurableSpace_le le_rfl
    have mp := mx.prodMk tail.read
    refine ⟨read_stopping stop hp.adapted hp.cadlag,(measurable_prepend n).comp mp,?_⟩
    intro B hb
    have late := stop.measurableSpace_mono hs
      (fun _ => WithTop.coe_le_coe.mpr le_self_add) _ hb
    have first : (P.restrict B).map (Shift.state σ X) =
        K (d 0) ∘ₘ (P.restrict B).map (Shift.state τ X) := tr (d 0) stop B hb
    change (P.restrict B).map ((prependState n) ∘
      (fun w => (Shift.state σ X w,sampleAfter X n e σ w))) = _
    rw [← Measure.map_map (measurable_prepend n) mp,tail.keep_start late,
      Measure.compProd_eq_comp_prod,Measure.map_comp _ _ (measurable_prepend n),
      first,Measure.comp_assoc,sampleKernel]

end Unified.Theory15
