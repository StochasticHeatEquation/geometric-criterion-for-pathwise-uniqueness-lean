import DotBias6.QCut
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Stable.Laplace Unified.Local16 Unified.Tail Unified.BridgeScale
open scoped NNReal ENNReal RealInnerProductSpace Classical
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {a : Index}
  {P Q : Measure Ω} {R : Ω → ℝ≥0 → ℝ → ℝ} {r v T : ℝ≥0}
  {G : Set Ω} {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ} {l : ℝ}
  {A B : ℝ≥0∞}

variable [IsProbabilityMeasure P] {D : MarkedPRM a P F}

theorem interval_sub {M : Measure Point} {f : Point → ℝ}
    (hf : Integrable f M) {s t : ℝ≥0} (h : s ≤ t) :
    (∫ p in before t, f p ∂M) - (∫ p in before s, f p ∂M) =
      ∫ p in before t, (if s < p.1 then f p else 0) ∂M := by
  rw [← integral_indicator (before_meas t),← integral_indicator (before_meas s),
    ← integral_sub (hf.indicator (before_meas t)) (hf.indicator (before_meas s)),
    ← integral_indicator (before_meas t)]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : p.1 ≤ s
  · simp [indicator,before,hp,hp.trans h,hp.not_gt]
  · by_cases ht : p.1 ≤ t <;> simp [indicator,before,hp,ht,lt_of_not_ge hp]

theorem center_event (c : QCamp D Q R T) (w : QWindow a F R v g) (hv : v ≤ T)
    {s t : ℝ≥0} (hst : s ≤ t) (hG : MeasurableSet[F s] G) :
    (∫ ω in G, cen D R g s ω ∂Q) = ∫ ω in G, cen D R g t ω ∂Q := by
  have h := center_mean c (w.after c hG) hv t
  have he : G.indicator (fun ω => cen D R g t ω - cen D R g s ω) =ᵐ[Q]
      cen D R ((futureSet s G).indicator g) t := by
    filter_upwards [int_N c.ac D w.orig] with ω hi
    by_cases hω : ω ∈ G
    · rw [indicator_of_mem hω,cen,cen,cen,sub_sub_sub_comm,interval_sub hi hst,
        interval_sub (int_mu w.tilt ω) hst]
      simp [futureSet,indicator,hω,weighted,mul_ite]
    · simp [cen,futureSet,indicator,hω,weighted]
  have hu := (center_mean c w hv t).1
  have hs := (center_mean c w hv s).1
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [← integral_sub hu.integrableOn hs.integrableOn,← integral_indicator (F.le s G hG),
    integral_congr_ae he]
  exact h.2

theorem center_martingale [F.IsComplete P] (c : QCamp D Q R T)
    (w : QWindow a F R v g) (hv : v ≤ T) :
    Martingale (fun t => cen D R g (min t v)) F Q := by
  letI := c.probability
  have ha : Adapted F (fun t => cen D R g (min t v)) :=
    fun t => (cen_adapt w.orig w.tilt.pred (D := D) (min t v)).mono
      (F.mono (min_le_left ..)) le_rfl
  have hi (t) := (center_mean c w hv (min t v)).1
  refine ⟨fun t => (ha t).stronglyMeasurable,?_⟩
  intro s t hst
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (ha s).aestronglyMeasurable).symm
  intro B hB _
  by_cases h : s ≤ v
  · rw [min_eq_left h]
    exact center_event c w hv (le_min hst h) hB
  · have h' := le_of_not_ge h
    rw [min_eq_right h',min_eq_right (h'.trans hst)]

#print axioms center_event
#print axioms center_martingale
end DotBias6
