import Unified.RenewEquation
import Unified.MildStable

/-! Bounded deterministic testing after restart at a random initial measure. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Stable
open Unified.Mild Unified.Gaussian

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM a P F} {γ : ℝ} {ξ : Ω → FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem JumpEvolution.operator (h : JumpEvolution D γ ξ X u)
    (hc : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, Clock.power u (a.val*γ) ω p ∂Clock.spaceTime T) < ∞)
    (T : ℝ≥0) :
    ∃ J, Mild.Operator P X T J ∧ ∀ f, Good f →
      ∃ I, Compensated D (timeMarkField γ u f) I ∧ J f =ᵐ[P] I T := by
  classical
  have hγ : 0 ≤ γ :=
    (one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans h.admissible.1
  have hex (f : Test) : ∃ I, Good f → Compensated D (timeMarkField γ u f) I := by
    by_cases hf : Good f
    · obtain ⟨hm,B,hb⟩ := hf
      obtain ⟨I,hi,_⟩ := (D.exists_compensated_iff
        (timeMarkField_predictable h.paths.predictable γ hm)).mpr
          (timeMarkField_localCost h.paths.predictable hγ hb hc)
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
    have hcost : LocalCost a P (timeMarkField γ u (fun _ ↦ B)) :=
      timeMarkField_localCost h.paths.predictable hγ (fun _ ↦ le_rfl) hc
    refine Compensated.dominated (fun n ↦ hi (f n) ⟨hm n,B,hb n⟩) (hi g hg) hcost ?_ ?_ T
    · intro n z
      simp only [timeMarkField,abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((hb n _).trans (le_abs_self _)) (abs_nonneg _)) (abs_nonneg _)
    · intro z
      exact ((hl (z.2.1,z.2.2.1)).mul tendsto_const_nhds).mul tendsto_const_nhds
  · intro s t hst ht f hf
    obtain ⟨L,hL,he⟩ := h.equation f hf
    filter_upwards [he,(hi _ (good_block s t hf)).unique (hL.block hst)] with ω hw heq
    have ha := heq T
    rw [min_eq_left ht,min_eq_left (hst.trans ht)] at ha
    rw [ha]
    obtain ⟨_, _, hs, es⟩ := hw.2 s
    obtain ⟨_, _, ht', et⟩ := hw.2 t
    have hsub := ht'.mono_set (Ioc_subset_Ioc_left s.coe_nonneg)
    refine ⟨hsub, ?_⟩
    have hu := setIntegral_union (s := Ioc (0 : ℝ) s) (t := Ioc (s : ℝ) t)
      (disjoint_left.mpr (fun _ hx hy => not_lt_of_ge hx.2 hy.1))
      measurableSet_Ioc hs hsub
    rw [Ioc_union_Ioc_eq_Ioc s.coe_nonneg (NNReal.coe_le_coe.mpr hst)] at hu
    rw [et,es,hu]
    ring

end Unified.Shift
#print axioms Unified.Shift.JumpEvolution.operator
