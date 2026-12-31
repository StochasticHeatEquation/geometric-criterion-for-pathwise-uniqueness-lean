import Unified.Theory10.EndpointLimits

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)
open SheTheorem Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv
variable {u v c : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}
variable {L : ℝ} (A : Heat) (hc : Multiplier F U c L) [F.IsComplete P] [F.IsRightContinuous]
    {G : Ω → ℝ × ℝ → ℝ}
variable {φ : ℝ → ℝ} {B : ℝ} {f : ℝ≥0 × ℝ → ℝ}
open Unified.Gaussian
open scoped BoundedContinuousFunction
variable {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {X : ℕ → Ω → FiniteMeasure ℝ} {Y : Ω → FiniteMeasure ℝ}
    {K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ} {Z : (ℝ → ℝ) → Ω → ℝ}
variable {ξ ν : Ω → FiniteMeasure ℝ} {n : ℕ} {I : Inserts F n} {q : Ω × ℝ≥0 × ℝ → ℝ}
variable {ε : ℕ → ℝ} {J : ℕ → ℝ≥0 → Ω → ℝ} {J₀ : ℝ≥0 → Ω → ℝ}
    {r : ℕ → Ω → ℝ} {r₀ z : Ω → ℝ}

/-- Pathwise L² distances tend to zero in probability. Finiteness is
included explicitly since lpNorm uses ENNReal.toReal. -/
structure FieldLimit (F : Filtration ℝ≥0 m) (P : Measure Ω) (T : ℝ≥0)
    (H : ℕ → ℝ≥0 → Ω → ℝ → ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) : Prop where
  pred : ∀ n, PredictableField F (H n)
  target : PredictableField F u
  sq : ∀ n, Square P T univ (H n)
  finite : Square P T univ u
  gap : TendstoInMeasure P
    (fun n ω => lpNorm (vecTest (H n) ω - vecTest u ω) 2 (box T univ)) atTop 0

def weighted (c u : ℝ≥0 → Ω → ℝ → ℝ) (f : ℝ≥0 × ℝ → ℝ) :=
  scalarRead (backward c f) u

include hc in
omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem weighted_meas (hp : PredictableField F u) (hf : Measurable f) (ω : Ω) :
    Measurable (weighted c u f ω) :=
  (vec_meas (backward_pred hc hp hf)).comp measurable_prodMk_left

include hc in
omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem weighted_gap (hS : S ≤ T) (hp : PredictableField F u) (hq : PredictableField F v)
    (hf : Measurable f) (hB : ∀ p, ‖f p‖ ≤ B) (ω : Ω) :
    eLpNorm (weighted c u f ω - weighted c v f ω) 2 (box S U) ≤
      ENNReal.ofReal (L*B) * eLpNorm (vecTest u ω - vecTest v ω) 2 (box T univ) := by
  have hl : box S U ≤ box T univ := Measure.restrict_mono_set _
    (show Ioc 0 S ×ˢ U ⊆ Ioc 0 T ×ˢ (univ : Set ℝ) from
      fun _ h => ⟨⟨h.1.1,h.1.2.trans hS⟩,trivial⟩)
  refine le_trans ?_ (mul_le_mul_right (eLpNorm_mono_measure _ hl) _)
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((weighted_meas hc hp hf ω).sub (weighted_meas hc hq hf ω)).aestronglyMeasurable ?_ _
  filter_upwards with p
  simp only [Pi.sub_apply,weighted,scalarRead,backward,smul_eq_mul,vecTest,
    ← sub_mul,← mul_sub,norm_mul]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hc.bound _ _ _) (hB _) (norm_nonneg _) hc.nonneg) (norm_nonneg _)

include hc in
omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem weighted_subseq (hS : S ≤ T) (hh : FieldLimit F P T H u)
    (hf : Measurable f) (hB : ∀ p, ‖f p‖ ≤ B)
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ ω ∂P,
      Tendsto (fun n => eLpNorm (weighted c (H (ns (k n))) f ω - weighted c u f ω)
        2 (box S U)) atTop (𝓝 0) := by
  obtain ⟨k,hk,ht⟩ := (hh.gap.comp hn).exists_seq_tendsto_ae
  refine ⟨k,hk,?_⟩
  filter_upwards [ht,hh.finite,ae_all_iff.mpr hh.sq] with ω hw hu hn'
  have he : Tendsto (fun n => eLpNorm (vecTest (H (ns (k n))) ω - vecTest u ω)
      2 (box T univ)) atTop (𝓝 0) := by
    have hl := (ENNReal.continuous_ofReal.tendsto _).comp hw
    rw [Pi.zero_apply,ENNReal.ofReal_zero] at hl
    refine hl.congr' (Eventually.of_forall fun n => ?_)
    exact ENNReal.ofReal_toReal ((hn' (ns (k n))).sub hu).eLpNorm_lt_top.ne
  have hb' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (L*B)) he
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hb'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb' (fun _ => bot_le)
    fun _ => weighted_gap hc hS (hh.pred _) hh.target hf hB ω

end Unified.Theory10
