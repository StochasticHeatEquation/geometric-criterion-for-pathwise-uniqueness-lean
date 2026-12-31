/- Pinned from Local16/True.lean at 7295bccc9.
Only the module paths and namespace change for the isolated group build. -/
import Unified.Local17.Root16RootMoment

/-! Transfer the conditional expectations of finite-window stochastic
integrals, for every event in the original filtration. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Root16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {H : Ω → ℝ≥0 → ℝ → ℝ} {I : ℝ≥0 → Ω → ℝ} {g : Ω × Point → ℝ}
  [F.IsComplete P] [F.IsRightContinuous]

omit [F.IsRightContinuous] in
theorem window_martingale (D : MarkedPRM a P F) (h : SimpleWindow a F g) :
    Martingale (D.value g) F P :=
  (D.process_martingale h.pred h.square).congr
    (fun t => (D.value_adapted h t).stronglyMeasurable) (fun t => (D.value_ae h t).symm)

theorem root_martingale (hi : Compensated D (driver H) I)
    (hc : ∀ T, (∫⁻ ω, amplitudeClock a H 0 T ω ^ (1/a.val) ∂P) < ∞) :
    Martingale I F P := by
  let u := trunc (exhaustion a) Nat.cast (driver H)
  have hu : Approx a F (driver H) u := canonical hi.predictable a
  have hm (n) := window_martingale D (hu.finite n)
  have ha := driver_adapted hi
  have hint (t) : Integrable (I t) P := by
    obtain ⟨n,hn⟩ := ((canonical_l1 hi t (hc t)).eventually
      (gt_mem_nhds ENNReal.zero_lt_top)).exists
    have he : Integrable (D.value (u n) t - I t) P :=
      ⟨((hm n).integrable t).1.sub (ha.measurable (i := t)).aestronglyMeasurable,hn⟩
    simpa only [sub_sub_cancel] using ((hm n).integrable t).sub he
  have hv (t) (B : Set Ω) : Tendsto (fun n => ∫ ω in B, D.value (u n) t ω ∂P) atTop
      (𝓝 (∫ ω in B, I t ω ∂P)) :=
    tendsto_setIntegral_of_L1 _ (hint t).1
      (Eventually.of_forall fun n => (hm n).integrable t) (canonical_l1 hi t (hc t)) B
  refine ⟨fun t => (ha t).stronglyMeasurable,?_⟩
  intro s t hst
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hint t)
    (fun _ _ _ => (hint s).integrableOn) ?_ (ha s).aestronglyMeasurable).symm
  intro B hB _
  exact tendsto_nhds_unique_of_eventuallyEq (hv s B) (hv t B)
    (Eventually.of_forall fun n => (hm n).setIntegral_eq hst hB)

end Unified.Local17.Root16

#check Unified.Local17.Root16.window_martingale
#print axioms Unified.Local17.Root16.window_martingale
#check Unified.Local17.Root16.root_martingale
#print axioms Unified.Local17.Root16.root_martingale
