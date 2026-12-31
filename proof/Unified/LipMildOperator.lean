import Unified.LipMildClock
import Unified.RenewWhiteOperator
import Unified.MildStable

/-! Operators on the two noises. The local Gaussian construction uses
WhiteInput. The compensated construction uses the linearity and dominated
convergence of the actual PRM integral, as in RenewJumpOperator. -/
open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
open Gaussian Stable Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {b : ℝ → ℝ → ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {a : Index} {D : MarkedPRM a P F}

open Unified.Mild

theorem WhiteEquation.operator (h : WhiteEquation W b μ X u)
    (hbm : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r)
    (T : ℝ≥0) :
    ∃ J, Operator P X T J ∧ ∀ f, Good f →
      ∃ (hH : PredictableField F (integrand 1 (amp b u) f))
        (hL : LocallySquareIntegrable P (integrand 1 (amp b u) f)),
        J f =ᵐ[P] fun ω => Real.sqrt 2 * localIntegral W hH hL T ω := by
  have hc := h.global_clock hbm hn
  have hpredict := amp_pred hbm h.paths.predictable
  have w : WhiteInput W 1 (amp b u) := ⟨hpredict,zero_le_one,
    fun t => hc.mono fun _ hw => hw t⟩
  refine ⟨w.noise T, ⟨w.noise_zero T,fun hf hg => w.noise_add hf hg T,
    fun hf hb hg hl => w.noise_limit hf hb hg hl T,?_⟩,?_⟩
  · intro s t hs ht φ hf
    obtain ⟨_,hL,he⟩ := h.amp_equation hn φ hf
    obtain ⟨B,hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
    have hp : Good (fun z => φ z.2) :=
      ⟨hf.1.continuous.measurable.comp measurable_snd,B,fun z => hB _⟩
    filter_upwards [he,w.noise_block hs ht hf] with ω hw hn
    obtain ⟨_,_,ha,ea⟩ := hw.2 s
    obtain ⟨_,_,hb,eb⟩ := hw.2 t
    have hsub := hb.mono_set (Ioc_subset_Ioc_left (show 0 ≤ (s : ℝ) from s.val_nonneg))
    refine ⟨hsub, ?_⟩
    have hu : Ioc (0:ℝ) s ∪ Ioc (s:ℝ) t = Ioc 0 (t:ℝ) := Ioc_union_Ioc_eq_Ioc s.val_nonneg (NNReal.coe_le_coe.mpr hs)
    have hi := setIntegral_union (s := Ioc (0 : ℝ) s) (t := Ioc (s : ℝ) t)
      (disjoint_left.mpr (fun _ hx hy => not_lt_of_ge hx.2 hy.1))
      measurableSet_Ioc ha hsub
    rw [hu] at hi
    rw [eb, ea, hi, hn, Pi.sub_apply]
    simp only [WhiteInput.noise,dite_eq_left hp]
    ring
  · intro f hf
    refine ⟨predictable_integrand hpredict 1 hf.1,w.testLocal hf,ae_of_all _ fun ω => ?_⟩
    simp only [WhiteInput.noise,dite_eq_left hf]

theorem JumpEquation.operator (h : JumpEquation D b μ X u)
    (hbm : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r)
    (T : ℝ≥0) :
    ∃ J, Mild.Operator P X T J ∧ ∀ f, Good f →
      ∃ I, Compensated D (timeMarkField 1 (amp b u) f) I ∧ J f =ᵐ[P] I T := by
  have hc := h.global_clock hbm hn
  have hpredict := amp_pred hbm h.paths.predictable
  classical
  have hγ : (0:ℝ) ≤ 1 := zero_le_one
  have hex (f : Test) : ∃ I, Good f → Compensated D (timeMarkField 1 (amp b u) f) I := by
    by_cases hf : Good f
    · obtain ⟨hm,B,hb⟩ := hf
      obtain ⟨I,hi,_⟩ := (D.exists_compensated_iff
        (timeMarkField_predictable hpredict 1 hm)).mpr
          (timeMarkField_localCost hpredict hγ hb hc)
      exact ⟨I,fun _ ↦ hi⟩
    · exact ⟨0, fun hx ↦ (hf hx).elim⟩
  choose I hi using hex
  have hadd {f g : Test} (hf : Good f) (hg : Good g) :
      I (f + g) T =ᵐ[P] I f T + I g T := by
    have ha := (hi f hf).add (hi g hg)
    have he : timeMarkField 1 (amp b u) f + timeMarkField 1 (amp b u) g = timeMarkField 1 (amp b u) (f+g) := by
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
    have hcost : LocalCost a P (timeMarkField 1 (amp b u) (fun _ ↦ B)) :=
      timeMarkField_localCost hpredict hγ (fun _ ↦ le_rfl) hc
    refine Compensated.dominated (fun n ↦ hi (f n) ⟨hm n,B,hb n⟩) (hi g hg) hcost ?_ ?_ T
    · intro n z
      simp only [timeMarkField,abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((hb n _).trans (le_abs_self _)) (abs_nonneg _)) (abs_nonneg _)
    · intro z
      exact ((hl (z.2.1,z.2.2.1)).mul tendsto_const_nhds).mul tendsto_const_nhds
  · intro s t hst ht f hf
    obtain ⟨L,hL,he⟩ := h.amp_equation hn f hf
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

end Unified.Couple
