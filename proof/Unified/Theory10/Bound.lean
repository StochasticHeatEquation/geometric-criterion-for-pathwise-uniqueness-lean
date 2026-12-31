import Unified.Theory10.DriftBound

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)

def capCost (a : Index) (M : ℝ) (T : ℝ≥0) (U : Set ℝ) :=
  2 * second a M + 2 * driftFactor a M T U

include hb hm in
theorem capCost_fin (a : Index) (T : ℝ≥0) : capCost a M T U ≠ ∞ :=
  ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) (second_fin hm a),
    ENNReal.mul_ne_top (by norm_num) (drift_fin hb a M T)⟩

include hu hb hm in
theorem cap_absent (hS : S ≤ T) (hr : M ≤ R) :
    ∀ᵐ ω ∂capMeasure D (upperBand a T hu hb hm),
      ω ∈ absent D (upperBand a S hu hb (hm.trans_le hr)) := by
  let B := upperBand a T hu hb hm
  have hw : ∀ᵐ ω ∂capMeasure D B, ω ∈ absent D B := ae_cond_mem (μ := P) (absent_meas D B)
  filter_upwards [hw] with ω hn
  exact measure_mono_null (show (upperBand a S hu hb (hm.trans_le hr)).carrier ⊆ B.carrier
    from fun _ hp => ⟨⟨hp.1.1,hp.1.2.trans hS⟩,hp.2.1,hr.trans_lt hp.2.2⟩) hn

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (b : HilbertBasis ι ℝ E) {H : ℝ≥0 → Ω → ℝ → E} {K J : ℝ≥0 → Ω → E}
variable [Countable ι] [F.IsComplete P] [F.IsRightContinuous]

include hu hb hm in
theorem full_bound (hS : S ≤ T) (h : Pred F H) (hs : ∀ s ω y, y ∉ U → H s ω y = 0)
    (hf : Square P S U H) (hi : (∫⁻ ω, power S U H ω ∂P) ≠ ∞)
    (hj : Jump b D H 0 S (bandSet U (Ioi 0)) J) :
    let Q := capMeasure D (upperBand a T hu hb hm)
    (∫⁻ ω, ‖J S ω‖ₑ ^ 2 ∂Q) ≤ capCost a M T U * ∫⁻ ω, power S U H ω ∂Q := by
  intro Q
  obtain ⟨K,hk⟩ := jump_exists b D h
    (show MeasurableSet (bandSet U (Ioc 0 M)) from measurable_snd (hu.prod measurableSet_Ioc))
    (jump_clock hu hb a hs hf)
  have hac := Measure.absolutelyContinuous_of_le_smul (cap_le D (upperBand a T hu hb hm))
  have he := hac.ae_le (vector_corrected D hu hb hm b h hf hk hj)
  have hk' : Measurable (K S) := (hk.1 S).mono (F.le _) le_rfl
  have hle : ∀ᵐ ω ∂Q, ‖J S ω‖ₑ ^ 2 ≤
      2 * ‖K S ω‖ₑ ^ 2 + 2 * (driftFactor a M T U * power S U H ω) := by
    filter_upwards [he,hac.ae_le hf,cap_absent D hu hb hm hS le_rfl] with ω hw hv hn
    rw [hw S le_rfl hn]
    exact (sub_sq _ _).trans (add_le_add le_rfl (mul_le_mul_right (drift_bound a M hS hv) _))
  refine (lintegral_mono_ae hle).trans ?_
  rw [lintegral_add_left (show Measurable (fun w => 2 * ‖K S w‖ₑ ^ 2) from
    measurable_const.mul (hk'.eNorm.pow_const (2 : ℕ))),
    lintegral_const_mul' _ _ (by norm_num),lintegral_const_mul' _ _ (by norm_num),
    lintegral_const_mul' _ _ (drift_fin hb a M T)]
  have e := vector_second D hu hb hm b h hf hi hk T
  dsimp only at e
  unfold Q
  rw [e,capCost,add_mul,mul_assoc,mul_assoc]

end Unified.Theory10
