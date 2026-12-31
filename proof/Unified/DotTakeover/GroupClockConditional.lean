import Unified.DotTakeover.GroupClockHit
import Unified.DotTakeover.Group13BackClock
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner

/- The localization in the intermediate full-clock estimate can be
   discarded.  We now apply that estimate to the paper's weak first
   crossing, and return a real conditional expectation at the same cut. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified Unified.Stable Unified.Tail Unified.Local16.ClockRoot
open Group13.Absorbing Group13.Back
open SHEClosed.Actual (amplitude)
open SHEClosed.Conditional (Scheme)
open scoped NNReal ENNReal
noncomputable section
namespace ClockHit
variable {Ω : Type*} {a γ x : ℝ} {r : ℝ≥0} {b : Paths.Field Ω}

theorem amount_le_full (hr : r < 1) (b : Paths.Field Ω) (a x : ℝ) (n : ℕ) (w : Ω) :
    amount a r (pole 1 x 1 b) n w ≤ clock a 0 1 (input r x b) w := by
  let t := tau a r (pole 1 x 1 b) n w
  have ht : t ≤ 1 := (tau_mem a hr (pole 1 x 1 b) n w).2.le
  have he : clock a r t (pole 1 x 1 b) w = clock a r t (input r x b) w := by
    unfold clock
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h : r < s.toNNReal := lt_of_not_ge fun e => hs.1.not_ge
      (Real.toNNReal_le_iff_le_coe.mp e)
    simp only [Group13.Back.input,pole,after,ite_eq_left h]
  refine he.trans_le ?_
  exact lintegral_mono_set (Ioc_subset_Ioc (by simpa using NNReal.coe_nonneg r)
    (NNReal.coe_le_coe.mpr ht))

def K (a γ : ℝ) :=
  unitConst a γ (if h : 1 < a ∧ a < 2 then poissonConstant ⟨a,h⟩ (a*γ)
    else gaussianConstant (a*γ))

def C (a γ : ℝ) : ℝ := (1 + K a γ).toReal

variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}

def stoppedReal (a x : ℝ) (r : ℝ≥0) (b : Paths.Field Ω) (n : ℕ) (w : Ω) :=
  (amount a r (pole 1 x 1 b) n w).toReal

structure Statement (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (X : Paths.Process Ω) (b : Paths.Field Ω) (a γ x : ℝ) (r : ℝ≥0) (n : ℕ) : Prop where
  stop : IsStoppingTime F (fun w => (tau a r (pole 1 x 1 b) n w : WithTop ℝ≥0))
  finite : ∀ w, amount a r (pole 1 x 1 b) n w ≤ n
  integrable : Integrable (stoppedReal a x r b n) P
  estimate : P[stoppedReal a x r b n | F r] ≤ᵐ[P] fun w =>
    C a γ * (start X x r w ^ (a*γ) + (P[stoppedReal a x r b n | F r] w)^γ)

theorem of_budget (ha : 1 < a) (ha' : a ≤ 2) (hg₀ : 1/a ≤ γ) (hg' : γ < 1)
    (hp : Paths.PredictableField F.predictable b) (hr : r < 1)
    (h : Budget P F X b a γ x r (K a γ)) (n : ℕ) :
    Statement P F X b a γ x r n := by
  have ha₀ := zero_lt_one.trans ha
  obtain ⟨hg,hj⟩ := exp_range ha hg₀
  have hc : K a γ ≠ ∞ := by
    apply unitConst_fin ha ha' hj hg hg'
    split <;> exact ENNReal.ofReal_ne_top
  have hC : (1 + K a γ) ≠ ∞ := ENNReal.add_ne_top.mpr ⟨by simp,hc⟩
  let A := amount a r (pole 1 x 1 b) n
  have hp' : PredictableField F (pole 1 x 1 b) := pole_pred hp 1 x 1
  have hm : Measurable A := amount_meas hp' ha₀ hr n
  have hA : ∀ w, A w ≤ n := amount_le_level ha₀ hr _ n
  have hi : (∫⁻ w, A w ∂P) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono (g := fun _ => (n : ℝ≥0∞)) hA)
    simp
  refine ⟨tau_stopping hp' ha₀ r n,hA,?_,?_⟩
  · exact (integrable_toReal_iff hm.aemeasurable
      (ae_of_all P fun w => ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (hA w))).mpr hi
  have he := cond_mono (F := F) (P := P) (amount_le_full hr b a x n) r
  unfold Budget at h
  unfold stoppedReal C
  filter_upwards [he,h,toReal_condLExp (F r) hm.aemeasurable hi,
    condLExp_ne_top (mΩ := F r) hi] with w hw hw' hreal hfin
  have H := self_bound hg hg'.le (hw.trans hw')
  have hf : datum X x a γ r w + (P⁻[A | F r] w) ^ γ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,(ENNReal.rpow_lt_top_of_nonneg hg hfin).ne⟩
  have e := ENNReal.toReal_mono (ENNReal.mul_ne_top hC hf) H
  rw [ENNReal.toReal_mul,ENNReal.toReal_add (show datum X x a γ r w ≠ ∞ from ENNReal.ofReal_ne_top)
    (ENNReal.rpow_lt_top_of_nonneg hg hfin).ne,← ENNReal.toReal_rpow,
    datum,ENNReal.toReal_ofReal (Real.rpow_nonneg (show 0 ≤ start X x r w from
      HeatStart.nonneg _ _ _) _)] at e
  change P[fun w => (A w).toReal | F r] w ≤ C a γ *
    (start X x r w ^ (a*γ) + (P[fun w => (A w).toReal | F r] w)^γ)
  rw [← hreal]
  exact e

theorem conditional_stopped_clock {d : Driver P F a} {c : Scheme a}
    (path : Local16.SchemePath d c γ μ X u) (x : ℝ) (hr : r < 1)
    (n : ℕ) (_hn : 1 ≤ n) :
    Statement P F X (amplitude c γ u) a γ x r n := by
  obtain ⟨mild,_,_⟩ := Theory15.regularized_mild_bounds path (le_refl μ.mass)
  cases d with
  | white Z =>
    change SHEClosed.Actual.Tight.Series.WhitePath Z c γ μ X u at path
    have he : WhiteEquation Z c γ μ X u := ⟨path.data,path.equation⟩
    have h := Gaussian.root_input Z he
    refine of_budget (by norm_num) le_rfl path.range.1 path.range.2 h.predictable hr ?_ n
    rw [K,dif_neg (by norm_num : ¬ (1 < (2:ℝ) ∧ (2:ℝ) < 2))]
    exact white_clock path.data h mild path.range.1 path.range.2 x hr
  | @marked δ D =>
    change SHEClosed.Actual.Tight.Series.MarkedPath D c γ μ X u at path
    have he : MarkedEquation D c γ μ X u := ⟨path.data,path.equation⟩
    have h := Stable.root_input he
    refine of_budget δ.property.1 δ.property.2.le path.range.1 path.range.2 h.predictable hr ?_ n
    rw [K,dif_pos (show 1 < δ.val ∧ δ.val < 2 from δ.property)]
    exact jump_clock path.data h mild path.range.1 path.range.2 x hr

end ClockHit
#check @ClockHit.conditional_stopped_clock
#print ClockHit.Statement
#print axioms ClockHit.amount_le_full
#print axioms ClockHit.of_budget
#print axioms ClockHit.conditional_stopped_clock
