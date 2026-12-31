import Unified.Theory09.Insertion
import Unified.Theory09.Fubini

open MeasureTheory Filter Set Unified.Stable SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : Index} {D : MarkedPRM ι P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ h M : ℝ} {A : ℝ → ℝ} {K : ℝ → ℝ → ℝ}

/-- Original Poisson coordinates, so the mark is multiplied by the predictable
amplitude before the relative size is formed. -/
def pairJump (γ : ℝ) (u : Paths.Field Ω) (w A : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (p : Ω × Point) :=
  pairIncrement A K (fun y => w y * (u p.2.1 p.1 y : ℝ)) p.2.2.1 (markField γ u w p.1 p.2)

theorem pairJump_pred (hu : Paths.PredictableField F.predictable u) (γ : ℝ)
    {w : ℝ → ℝ} (hw : Measurable w) (hA : Measurable A) (hk : Measurable (Function.uncurry K)) :
    MarkedPredictable F (pairJump γ u w A K) := by
  have hm := markField_predictable hu γ hw
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hv : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu
  exact measurable_increment (v := fun p : (ℝ≥0 × Ω) × ℝ × ℝ =>
    fun y => w y * (u p.1.1 p.1.2 y : ℝ)) hA hk
    ((hw.comp measurable_snd).mul (NNReal.continuous_coe.measurable.comp
      (hv.comp (measurable_fst.fst.prodMk measurable_snd)))) measurable_snd.fst hm

omit m in
theorem pairJump_spent (ι : Index) (γ : ℝ) {w : ℝ → ℝ} {B : ℝ}
    (hw : ∀ y, w y ∈ Icc 0 B) (hm : 0 ≤ M) (hA : ∀ x, 0 ≤ x → |A x| ≤ M*x)
    (hd : ∀ x r, 0 ≤ x → 0 ≤ r → |A (x+r) - A x| ≤ M*r)
    (hk : ∀ x y, |K x y| ≤ 1) (u : Paths.Field Ω) (ω : Ω) (r : ℝ≥0) :
    spent ι (pairJump γ u w A K) ω r ≤
      spent ι (fun p => markField γ u (fun _ => 5*M*B) p.1 p.2) ω r := by
  apply lintegral_mono
  intro p
  have h₁ := Real.rpow_nonneg (NNReal.coe_nonneg (u p.1 ω p.2.1)) γ
  have h₂ := le_max_right p.2.2 0
  have he : |pairJump γ u w A K (ω,p)| ≤ |markField γ u (fun _ => 5*M*B) ω p| := by
    refine (pairIncrement_le hm hA hd hk (fun y => mul_nonneg (hw y).1 (NNReal.coe_nonneg _))
      p.2.1 (mul_nonneg (mul_nonneg (hw p.2.1).1 h₁) h₂)).trans ?_
    refine le_trans ?_ (le_abs_self _)
    unfold markField
    simp only [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hw _).2 (by positivity)) h₁) h₂
  have hn : ‖pairJump γ u w A K (ω,p)‖ₑ ≤ ‖markField γ u (fun _ => 5*M*B) ω p‖ₑ := by
    rw [Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal he
  exact min_le_min (pow_le_pow_left₀ zero_le hn 2) hn

/-- The compensated jump process for the actual two-point update exists.
Its stopped value is integrable and centered, for every bounded measurable
kernel and scalar prefactor with the displayed linear bounds. -/
theorem pairJump_centered [F.IsRightContinuous] [F.IsComplete P]
    (S : Stable.Solution D γ μ X u) (ha : 0 < a) (hh : a ≤ h)
    (k x : ℝ) (n : ℕ) (T t : ℝ≥0) (hm : 0 ≤ M) (hAm : Measurable A)
    (hA : ∀ z, 0 ≤ z → |A z| ≤ M*z)
    (hd : ∀ z r, 0 ≤ z → 0 ≤ r → |A (z+r) - A z| ≤ M*r)
    (hK : Measurable (Function.uncurry K)) (hk : ∀ y z, |K y z| ≤ 1) :
    let σ := shapeStop X u a (ι.val*γ) n T t
    ∃ I, Compensated D (pairJump γ u (weight h k x) A K) I ∧ Adapted F I ∧
      Measurable (Function.uncurry I) ∧ (∀ ω, IsCadlag (fun s => I s ω)) ∧
      Integrable (fun ω => I (endTime σ t ω) ω) P ∧ (∫ ω, I (endTime σ t ω) ω ∂P) = 0 := by
  intro σ
  have ht (ω : Ω) : σ ω ≤ t := min_le_left ..
  have hθ := endTime_eq ht
  have hs : IsStoppingTime F (fun ω => (endTime σ t ω : WithTop ℝ≥0)) := by
    simp_rw [hθ]
    exact shapeStop_time S.paths ha _ n T t
  have hle (ω : Ω) : (endTime σ t ω : WithTop ℝ≥0) ≤ energyStop (rootRate u (ι.val*γ)) n ω := by
    rw [hθ]
    exact (min_le_right ..).trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_left ..)))
  have hγ := (one_div_pos.mpr (zero_lt_one.trans ι.property.1)).le.trans S.admissible.1
  obtain ⟨_,B,_,_,hw⟩ := weight_window ha hh |x| k
  have hv (y) : weight h k x y ∈ Icc 0 B :=
    ⟨weight_nonneg (ha.trans_le hh) k x y,(hw h ⟨hh,le_rfl⟩ x le_rfl y).2⟩
  have hb := pairJump_spent ι γ hv hm hA hd hk u
  have hp := pairJump_pred S.paths.predictable γ (weight_measurable (ha.trans_le hh) k x) hAm hK
  have hconst : ∀ y : ℝ, ‖(fun _ : ℝ => 5*M*B) y‖ ≤ ‖5*M*B‖ := fun _ => le_rfl
  have hc : LocalCost ι P (pairJump γ u (weight h k x) A K) := by
    intro r
    filter_upwards [localCost_of_clock S.paths.predictable hγ measurable_const hconst
      S.global_clock r] with ω hω
    exact (hb ω r).trans_lt hω
  obtain ⟨I,hi,hf,hg,hc'⟩ := (D.exists_compensated_iff hp).mpr hc
  refine ⟨I,hi,hf,hg,hc',?_⟩
  have he := stopped_compensated_mean hi _ hs
    (lt_of_le_of_lt (lintegral_mono fun ω => hb ω (endTime σ t ω))
      (mark_clock_bounded ι S.paths.predictable hγ measurable_const hconst hle)) t
  simpa only [min_eq_left (endTime_le σ t _)] using he

end Unified.Theory09
