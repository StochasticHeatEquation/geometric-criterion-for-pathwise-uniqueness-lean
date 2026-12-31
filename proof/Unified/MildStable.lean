import Unified.MildStableRisk
import Unified.MildBasic
import Unified.BridgeTesting
import Unified.BridgeRestart

/-! A fixed-terminal-time operator for bounded measurable deterministic tests
of the original stable noise. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable
open Unified.Mild Unified.Gaussian

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM a P F} {γ : ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem Compensated.block {I : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ}
    (hi : Compensated D (fun z ↦ markField γ u f z.1 z.2) I)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Compensated D (timeMarkField γ u (block s t f))
      (fun r ω ↦ I (min t r) ω - I (min s r) ω) := by
  have ha := (hi.after s).sub (hi.after t)
  convert ha using 1
  · ext z
    by_cases hs : s < z.2.1
    · by_cases ht : t < z.2.1
      · simp [timeMarkField,markField,Mild.block,indicator,futureSet,hs,ht,not_le.mpr ht]
      · simp [timeMarkField,markField,Mild.block,indicator,futureSet,hs,ht,le_of_not_gt ht]
    · have ht := not_lt.mpr ((le_of_not_gt hs).trans hst)
      simp [timeMarkField,markField,Mild.block,indicator,futureSet,hs,ht]
  · ext r ω
    simp only [Pi.sub_apply]
    ring

theorem LocalSolution.operator (h : LocalSolution D γ μ X u) (T : ℝ≥0) :
    ∃ J, Mild.Operator P X T J ∧ ∀ f, Good f →
      ∃ I, Compensated D (timeMarkField γ u f) I ∧ J f =ᵐ[P] I T := by
  classical
  have hex (f : Test) : ∃ I, Good f → Compensated D (timeMarkField γ u f) I := by
    by_cases hf : Good f
    · obtain ⟨hm,B,hb⟩ := hf
      obtain ⟨I,hi,_⟩ := h.time_test_version hm hb
      exact ⟨I,fun _ ↦ hi⟩
    · exact ⟨0, fun hx ↦ (hf hx).elim⟩
  choose I hi using hex
  have hadd {f g : Test} (hf : Good f) (hg : Good g) :
      I (f + g) T =ᵐ[P] I f T + I g T := by
    have ha := (hi f hf).add (hi g hg)
    have he : timeMarkField γ u f + timeMarkField γ u g = timeMarkField γ u (f+g) := by
      ext z
      simp [timeMarkField,add_mul]
    rw [he] at ha
    filter_upwards [(hi _ (hf.add hg)).unique ha] with ω hw
    exact hw T
  refine ⟨fun f ↦ I f T, ⟨?_,fun hf hg ↦ hadd hf hg,?_,?_⟩,fun f hf ↦ ⟨I f,hi f hf,EventuallyEq.rfl⟩⟩
  · have hz : Good 0 := ⟨measurable_const,0,fun z ↦ by simp⟩
    have he := hadd hz hz
    rw [zero_add] at he
    filter_upwards [he] with ω hw
    exact (add_left_cancel ((add_zero _).trans hw)).symm
  · intro f g B hm hb hg hl
    have hc : LocalCost a P (timeMarkField γ u (fun _ ↦ B)) :=
      timeMarkField_localCost h.paths.predictable
        ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans h.admissible.1)
        (fun _ ↦ le_rfl) h.global_clock
    refine Compensated.dominated (fun n ↦ hi (f n) ⟨hm n,B,hb n⟩) (hi g hg) hc ?_ ?_ T
    · intro n z
      simp only [timeMarkField,abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((hb n _).trans (le_abs_self _)) (abs_nonneg _)) (abs_nonneg _)
    · intro z
      exact ((hl (z.2.1,z.2.2.1)).mul tendsto_const_nhds).mul tendsto_const_nhds
  · intro s t hst ht f hf
    obtain ⟨L,hL,he⟩ := h.increments f hf
    filter_upwards [he,(hi _ (good_block s t hf)).unique (hL.block hst)] with ω hw heq
    have ha := heq T
    rw [min_eq_left ht,min_eq_left (hst.trans ht)] at ha
    rw [ha]
    exact hw s t hst

end Unified.Stable
#print axioms Unified.Stable.LocalSolution.operator
#print axioms Unified.Stable.Compensated.dominated
#print axioms Unified.Stable.Compensated.block
