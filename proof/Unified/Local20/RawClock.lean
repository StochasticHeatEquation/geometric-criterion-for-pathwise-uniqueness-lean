import Unified.Local20.TruncatedInput
import Unified.Local20.SameNoise
import Unified.ConvKernel

/-! Compactly supported multipliers, review 56. The first moment of
the unweighted clock root follows from the *weighted* norm of X. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a B N : ℝ} {b X H : Ω → Field}

def rawDriver (H : Ω → Field) (s : ℝ≥0) (ω : Ω) (z : ℝ) : Conv.Space :=
  H ω (s,z) • Conv.atom 1 s z

private theorem scalar_pred {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (p : Tail.Pred F (readField H)) (f : ℝ≥0 × ℝ → E) (hf : Measurable f) :
    Tail.Pred F (fun s ω z => readField H s ω z • f (s,z)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => p.1.1) :=
    (SheTheorem.Picard.predictable_time (F := F)).comp measurable_fst
  have hh : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => readField H p.1.1 p.1.2 p.2) := p
  exact hh.smul (hf.comp (ht.prodMk measurable_snd))

theorem raw_pred (p : Tail.Pred F (readField H)) : Tail.Pred F (rawDriver H) :=
  scalar_pred p _ (Conv.measurable_atom 1)

theorem linear_pred (p : Tail.Pred F (readField b)) (q : Tail.Pred F (readField X)) :
    Tail.Pred F (readField (linearInput b X)) := by
  unfold Tail.Pred at *
  exact p.mul q

omit m in
theorem raw_clock_bound (ha : 0 < a) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (H : Ω → Field) (ω : Ω), Measurable (H ω) →
      Tail.clock a 0 1 (rawDriver H) ω ^ (1/a) ≤ C * eLpNorm' (H ω) a slab := by
  obtain ⟨K,hK⟩ := Conv.atom_bdd 1
  refine ⟨‖K‖ₑ, by finiteness, fun H ω hm => ?_⟩
  rw [← eLpNorm'_const_smul _ ha, eLpNorm', slab_eq, Tail.clock,
    NNReal.coe_zero, NNReal.coe_one]
  have h : Measurable (K • H ω) := measurable_const.smul hm
  rw [lintegral_prod _ ((h.eNorm.pow_const a).aemeasurable)]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  apply lintegral_mono
  intro z
  apply ENNReal.rpow_le_rpow _ ha.le
  rw [← ofReal_norm, ← ofReal_norm, rawDriver, Pi.smul_apply, norm_smul,
    norm_smul, Real.coe_toNNReal _ hs.1.le, mul_comm ‖K‖]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    ((hK _ _).trans (le_abs_self K)) (norm_nonneg _))

def Supported (P : Measure Ω) (N : ℝ) (b : Ω → Field) :=
  ∀ᵐ ω ∂P, ∀ᵐ p ∂slab, N < |p.2| → b ω p = 0

/-- No unweighted moment of X is required. -/
theorem compact_clock (ha : 1 < a) (ha' : a ≤ 2) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hb : Coefficient P B b) (hs : Supported P N b) (hx : FiniteWeighted P 2 X) :
    (∀ᵐ ω ∂P, Tail.clock a 0 1 (rawDriver (linearInput b X)) ω ≠ ∞) ∧
    (∫⁻ ω, Tail.clock a 0 1 (rawDriver (linearInput b X)) ω ^ (1/a) ∂P) < ∞ := by
  have ha₀ := zero_lt_one.trans ha
  obtain ⟨C,hC,hc⟩ := raw_clock_bound (Ω := Ω) ha₀
  obtain ⟨D,hD,hd⟩ := truncated_input ha ha' hB hN
  have hu : ∀ᵐ ω ∂P, Tail.clock a 0 1 (rawDriver (linearInput b X)) ω ^ (1/a) ≤
      C * D * ‖normAt 2 X ω‖ₑ := by
    filter_upwards [hb.meas,hb.bound,hs,hx.meas,hx.finite] with ω hm hh hp hm' hi
    refine (hc _ ω (hm.mul hm')).trans ?_
    rw [mul_assoc,← ofReal_norm,Real.norm_of_nonneg (show 0 ≤ normAt 2 X ω from
      wNorm_nonneg _ _),normAt,wNorm,ENNReal.ofReal_toReal hi]
    exact mul_le_mul_right (hd (b ω) (X ω) (measurable_weight.smul hm').aestronglyMeasurable
      ((hh.and hp).mono fun _ h => ⟨(abs_of_nonneg h.1.1).trans_le h.1.2,h.2⟩)) _
  have hCD := ENNReal.mul_lt_top hC hD
  constructor
  · filter_upwards [hu] with ω hw he
    rw [he,ENNReal.top_rpow_of_pos (by positivity)] at hw
    exact (not_lt_of_ge hw) (ENNReal.mul_lt_top hCD (by finiteness))
  · refine (lintegral_mono_ae hu).trans_lt ?_
    rw [lintegral_const_mul' _ _ hCD.ne]
    exact ENNReal.mul_lt_top hCD hx.integrable.hasFiniteIntegral

end Unified.Local20

#check Unified.Local20.compact_clock
#print axioms Unified.Local20.raw_pred
#print axioms Unified.Local20.linear_pred
#print axioms Unified.Local20.compact_clock
