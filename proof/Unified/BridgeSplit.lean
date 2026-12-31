import Unified.BridgeApprox
import Unified.BridgeFinite
import Unified.BridgeMax

/-! The maximal inequality for a compensated primitive, split at unit size. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace Unified.Stable
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {g : Ω × Point → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]

theorem MarkedPRM.raw_split (D : MarkedPRM a P F) (h : SimpleWindow a F g)
    (T : ℝ≥0) {ε : ℝ} (he : 0 < ε) :
    P {ω | ∃ t ≤ T, ε < |raw a (D.N ω) (fun q => g (ω,q)) t|} ≤
      (∫⁻ z, cost (g z) ∂P.prod (intensity a)) / (ENNReal.ofReal (ε / 2))^2 +
      (2 * ∫⁻ z, cost (g z) ∂P.prod (intensity a)) / ENNReal.ofReal (ε / 2) := by
  let u := fun z ↦ if ‖g z‖ₑ ≤ 1 then g z else 0
  obtain ⟨B,hB⟩ := h.bounded
  obtain ⟨A,hA⟩ := h.support
  have hp : MarkedPredictable F u := by
    have hm : Measurable (fun x : ℝ ↦ if ‖x‖ₑ ≤ 1 then x else 0) :=
      Measurable.ite (measurableSet_le measurable_id.eNorm measurable_const) measurable_id measurable_const
    exact hm.comp h.pred
  have huB : ∀ z, ‖u z‖ ≤ B := by
    intro z
    dsimp [u]
    split
    · exact hB z
    · rw [abs_zero]; exact (norm_nonneg _).trans (hB z)
  have huA : ∀ z, z.2 ∉ A.carrier → u z = 0 := by
    intro z hz
    simp [u,hA z hz]
  have hu : SimpleWindow a F u := ⟨hp, ⟨B,huB⟩, ⟨A,huA⟩⟩
  have hv := h.sub hu
  obtain ⟨C,hC⟩ := hv.bounded
  obtain ⟨S,hS⟩ := hv.support
  have hf := MarkedPRM.finite_memLp (P := P) A hp huB huA
  have h1 := D.process_maximal hp hf
    (M := fun t ω ↦ raw a (D.N ω) (fun q ↦ u (ω,q)) t)
    (D.raw_cadlag A hp huB huA) (fun t ↦ (D.process_raw A hp huB huA hf t).symm) T (half_pos he)
  have h2 := D.raw_maximal S hv.pred hC hS T (half_pos he)
  refine le_trans (le_trans (measure_mono_ae ?_) (measure_union_le ..))
    (add_le_add (le_trans h1 ?_) (le_trans h2 ?_))
  · filter_upwards [D.raw_sub A h.pred hB hA A hp huB huA] with ω hw
    rintro ⟨t,ht,hgt⟩
    by_cases hx : ε / 2 < |raw a (D.N ω) (fun q ↦ u (ω,q)) t|
    · exact .inl ⟨t,ht,hx⟩
    refine .inr ⟨t,ht,?_⟩
    simp only [Pi.sub_apply,hw]
    linarith [abs_sub_abs_le_abs_sub (raw a (D.N ω) (fun q ↦ g (ω,q)) t)
      (raw a (D.N ω) (fun q ↦ u (ω,q)) t)]
  · apply ENNReal.div_le_div_right
    apply lintegral_mono
    intro z
    dsimp [u,cost]
    split
    · rename_i hz
      exact le_min le_rfl (by rw [sq]; exact mul_le_of_le_one_right' hz)
    · simp
  · apply ENNReal.div_le_div_right
    apply mul_le_mul_right
    apply lintegral_mono
    intro z
    simp only [Pi.sub_apply,u,cost]
    split
    · simp
    · rename_i hz
      rw [sub_zero]
      exact le_min (by rw [sq]; exact le_mul_of_one_le_right' (le_of_not_ge hz)) le_rfl

end Unified.Stable
