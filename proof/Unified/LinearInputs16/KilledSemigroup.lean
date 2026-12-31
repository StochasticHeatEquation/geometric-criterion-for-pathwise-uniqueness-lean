import Unified.LinearInputs16.CanonicalBridge

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16
open Unified.Theory10
open Unified.Theory07.Killing (past future past_meas future_meas Wiener_split)

theorem split_live (V : Window) (s t : ℝ≥0) (x : ℝ) (w : Traj) :
    w ∈ V.live (((s+t:ℝ≥0):ℝ),x) ↔
    Unified.Theory07.Killing.past s w ∈ V.live ((s:ℝ),x) ∧
      future s w ∈ V.live ((t:ℝ),x + Unified.Theory07.Killing.past s w s) := by
  simp only [Window.live_iff,Real.toNNReal_coe]
  constructor
  · intro h
    constructor
    · intro r hr
      change x + w (min r s) ∈ V.V
      rw [min_eq_left hr]
      exact h r (hr.trans (le_self_add ..))
    · intro r hr
      change x + w (min s s) + (w (s+r)-w s) ∈ V.V
      rw [min_self]
      have he : x + w s + (w (s+r)-w s) = x + w (s+r) := by ring
      rw [he]
      exact h (s+r) (add_le_add_right hr s)
  · rintro ⟨h,k⟩ r hr
    by_cases hsr : r ≤ s
    · have he := h r hsr
      change x + w (min r s) ∈ V.V at he
      rwa [min_eq_left hsr] at he
    · have hh : r-s ≤ t := tsub_le_iff_right.mpr (by simpa only [add_comm] using hr)
      have he := k (r-s) hh
      change x + w (min s s) + (w (s+(r-s))-w s) ∈ V.V at he
      rw [min_self,add_tsub_cancel_of_le (le_of_not_ge hsr)] at he
      have hE : x + w s + (w r-w s) = x + w r := by ring
      rwa [hE] at he

def splitRowEvent (V : Window) (s t : ℝ≥0) (x : ℝ) (B : Set ℝ) : Set (Traj × Traj) :=
  {z | z.1 ∈ V.live ((s:ℝ),x) ∧
    z.2 ∈ V.live ((t:ℝ),x+z.1 s) ∧ x+z.1 s+z.2 t ∈ B}

theorem splitRowEvent_meas (V : Window) (s t : ℝ≥0) (x : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (splitRowEvent V s t x B) := by
  have h1 : Measurable (fun z : Traj × Traj => ((t:ℝ),x+z.1 s)) :=
    measurable_const.prodMk (measurable_const.add ((ContinuousMap.measurable_eval _).comp measurable_fst))
  have h2 : Measurable (fun z : Traj × Traj => x+z.1 s+z.2 t) :=
    (measurable_const.add ((ContinuousMap.measurable_eval _).comp measurable_fst)).add
      ((ContinuousMap.measurable_eval _).comp measurable_snd)
  exact (measurable_fst (V.live_meas ((s:ℝ),x))).inter
    (((h1.prodMk measurable_snd) (survives_open V.opened).measurableSet).inter (h2 hB))

theorem canonical_trans_semigroup (V : Window) (s t : ℝ≥0) (x : ℝ)
    {B : Set ℝ} (hB : MeasurableSet B) :
    V.trans canonicalWiener (((s+t:ℝ≥0):ℝ),x) B =
      ∫⁻ y, V.trans canonicalWiener ((t:ℝ),y) B ∂V.trans canonicalWiener ((s:ℝ),x) := by
  have hM := splitRowEvent_meas V s t x hB
  have hF := (past_meas s).prodMk (future_meas s)
  have he : endpoint (((s+t:ℝ≥0):ℝ),x) ⁻¹' B ∩ V.live (((s+t:ℝ≥0):ℝ),x) =
      (fun w => (Unified.Theory07.Killing.past s w,future s w)) ⁻¹' splitRowEvent V s t x B := by
    ext w
    change (endpoint (((s+t:ℝ≥0):ℝ),x) w ∈ B ∧ w ∈ V.live (((s+t:ℝ≥0):ℝ),x)) ↔
      Unified.Theory07.Killing.past s w ∈ V.live ((s:ℝ),x) ∧ future s w ∈ V.live ((t:ℝ),x+Unified.Theory07.Killing.past s w s) ∧
      x+Unified.Theory07.Killing.past s w s+future s w t ∈ B
    rw [split_live V s t x w]
    have hh : endpoint (((s+t:ℝ≥0):ℝ),x) w = x+Unified.Theory07.Killing.past s w s+future s w t := by
      simp only [endpoint,Real.toNNReal_coe]
      change x+w (s+t) = x+w (min s s)+(w (s+t)-w s)
      rw [min_self]
      ring
    rw [hh]
    tauto
  rw [V.trans_eval canonicalWiener _ hB,he,← Measure.map_apply hF hM,Wiener_split,Measure.prod_apply hM,
    lintegral_map (measurable_measure_prodMk_left hM) (past_meas s)]
  change _ = ∫⁻ y, V.trans canonicalWiener ((t:ℝ),y) B ∂(canonicalWiener.restrict (V.live ((s:ℝ),x))).map (endpoint ((s:ℝ),x))
  have hm : Measurable (fun y => V.trans canonicalWiener ((t:ℝ),y) B) :=
    ((Kernel.measurable_coe (V.trans canonicalWiener) hB).comp (measurable_const.prodMk measurable_id))
  rw [lintegral_map hm (Window.eval_meas ((s:ℝ),x)),← lintegral_indicator (V.live_meas ((s:ℝ),x))]
  apply lintegral_congr
  intro w
  have hE : Prod.mk (Unified.Theory07.Killing.past s w) ⁻¹' splitRowEvent V s t x B =
      {v | w ∈ V.live ((s:ℝ),x) ∧ v ∈ V.live ((t:ℝ),x+w s) ∧ x+w s+v t ∈ B} := by
    have hP : Unified.Theory07.Killing.past s w ∈ V.live ((s:ℝ),x) ↔ w ∈ V.live ((s:ℝ),x) := by
      simp only [Window.live_iff,Real.toNNReal_coe]
      constructor <;> intro h r hr
      · have hh := h r hr
        change x+w (min r s) ∈ V.V at hh
        simpa only [min_eq_left hr] using hh
      · change x+w (min r s) ∈ V.V
        rw [min_eq_left hr]
        exact h r hr
    ext v
    change (Unified.Theory07.Killing.past s w ∈ V.live ((s:ℝ),x) ∧ v ∈ V.live ((t:ℝ),x+Unified.Theory07.Killing.past s w s) ∧ x+Unified.Theory07.Killing.past s w s+v t ∈ B) ↔ _
    rw [hP]
    change (_ ∧ v ∈ V.live ((t:ℝ),x+w (min s s)) ∧ x+w (min s s)+v t ∈ B) ↔ _
    rw [min_self]
    rfl
  rw [hE]
  by_cases hh : w ∈ V.live ((s:ℝ),x)
  · rw [indicator_of_mem hh,V.trans_eval canonicalWiener _ hB]
    apply congrArg canonicalWiener
    ext v
    simp only [mem_setOf_eq,hh,true_and,mem_inter_iff,mem_preimage,endpoint,Real.toNNReal_coe]
    tauto
  · rw [indicator_of_notMem hh]
    simp [hh]

end Unified.LinearInputs16
#print axioms Unified.LinearInputs16.canonical_trans_semigroup
