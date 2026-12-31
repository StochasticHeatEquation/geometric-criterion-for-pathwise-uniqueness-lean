import Unified.Theory11.AtomicHilbertError14

/- Exact quadratic clock on the physical measure, including the size of
   each mark. The constant is exactly two for every positive integer n. -/
noncomputable section
open MeasureTheory Set Filter Unified.Stable Unified.Tail SHEClosed.Actual.Limit
open scoped NNReal ENNReal
namespace SHEG14.Selected

private theorem rate_time_clock {E Ω : Type*} [NormedAddCommGroup E]
    (K : ℝ≥0 → Ω → ℝ → E) (r T : ℝ≥0) (ω : Ω) :
    (∫⁻ s in Ioc r T, ∫⁻ y, ‖K s ω y‖ₑ ^ (2:ℕ) ∂volume
      ∂((volume : Measure ℝ).comap NNReal.toReal)) = clock 2 r T K ω := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hpre : NNReal.toReal ⁻¹' Ioc (r:ℝ) (T:ℝ) = Ioc r T := by ext s; simp
  let f := fun s : ℝ => ∫⁻ y, ‖K s.toNNReal ω y‖ₑ ^ (2:ℕ)
  have hc : (∫⁻ s in Ioc (r:ℝ) (T:ℝ), f s) =
      ∫⁻ s in Ioc r T, f (s:ℝ) ∂((volume : Measure ℝ).comap NNReal.toReal) := by
    rw [← he.lintegral_map f, ← hpre, ← Measure.restrict_map he.measurable measurableSet_Ioc,
      he.map_comap, NNReal.range_coe, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (show Ioc (r:ℝ) (T:ℝ) ⊆ Ici 0 from
        fun _ hx => r.val_nonneg.trans hx.1.le)]
  simpa only [clock, f, Real.toNNReal_coe, ENNReal.rpow_ofNat] using hc.symm

variable {n : ℕ} {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem size_rate (hn : 0 < n) (x : E) :
    (∫⁻ z : ℝ, ‖z • x‖ₑ ^ (2:ℕ)
      ∂(ENNReal.ofReal (2*(n:ℝ)^2) • Measure.dirac (1/(n:ℝ)))) =
      2 * ‖x‖ₑ ^ (2:ℕ) := by
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_dirac,
    ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast,
    ← ofReal_norm,norm_smul,ENNReal.ofReal_mul (norm_nonneg _),
    Real.norm_of_nonneg (by positivity),one_div,ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast,mul_pow,← ENNReal.inv_pow,
    ← mul_assoc,mul_assoc (2:ℝ≥0∞),ENNReal.mul_inv_cancel (by positivity)
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n)),mul_one,ofReal_norm]

theorem size_clock [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hn : 0 < n) (H : ℝ≥0 → Ω → ℝ → E) (ω : Ω)
    (hm : Measurable (fun p : ℝ≥0 × ℝ => H p.1 ω p.2)) (r T : ℝ≥0) :
    (∫⁻ p in (Ioc r T ×ˢ (univ : Set (ℝ × ℝ))),
      ‖p.2.2 • H p.1 ω p.2.1‖ₑ ^ (2:ℕ) ∂rate n) =
      2 * clock 2 r T H ω := by
  let ν := ENNReal.ofReal (2*(n:ℝ)^2) • Measure.dirac (1/(n:ℝ))
  have : IsFiniteMeasure ν := by
    constructor
    unfold ν
    rw [Measure.smul_apply,smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _),mul_one]
    exact ENNReal.ofReal_lt_top
  have h : Measurable (fun p : Point => ‖p.2.2 • H p.1 ω p.2.1‖ₑ ^ (2:ℕ)) :=
    (measurable_snd.snd.smul (hm.comp (measurable_fst.prodMk measurable_snd.fst))).eNorm.pow_const 2
  change (∫⁻ p in Ioc r T ×ˢ (univ : Set (ℝ × ℝ)), ‖p.2.2 • H p.1 ω p.2.1‖ₑ ^ (2:ℕ)
    ∂(((volume : Measure ℝ).comap NNReal.toReal).prod (volume.prod ν))) = _
  rw [← Measure.prod_restrict,Measure.restrict_univ,lintegral_prod _ h.aemeasurable,
    ← rate_time_clock,← lintegral_const_mul' _ _ (by norm_num)]
  apply lintegral_congr
  intro s
  have hs : Measurable (fun q : ℝ × ℝ => ‖q.2 • H s ω q.1‖ₑ ^ (2:ℕ)) :=
    h.comp measurable_prodMk_left
  dsimp only
  rw [lintegral_prod _ hs.aemeasurable,← lintegral_const_mul' _ _ (by norm_num)]
  exact lintegral_congr fun y => size_rate hn (H s ω y)

variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} {H : ℝ≥0 → Ω → ℝ → E}

theorem support (D : MarkedPRM a P F) (hn : 0 < n) (ω : Ω) :
    noise D hn ω {q | q.2.2 ≠ 1/(n:ℝ)} = 0 := by
  have hs : MeasurableSet {q : Point | q.2.2 ≠ 1/(n:ℝ)} :=
    (measurableSet_eq_fun measurable_snd.snd measurable_const).compl
  rw [noise,selected_eval _ _ hs]
  have he : origin (atomic a hn) {q | q.2.2 ≠ 1/(n:ℝ)} = ∅ := by
    ext q
    simp [origin,relabel,atomic]
  rw [he,measure_empty]

theorem pred_clock [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hn : 0 < n) (p : Pred F H) (ω : Ω) (r T : ℝ≥0) :
    (∫⁻ q in (Ioc r T ×ˢ (univ : Set (ℝ × ℝ))),
      ‖q.2.2 • H q.1 ω q.2.1‖ₑ ^ (2:ℕ) ∂rate n) =
      2 * clock 2 r T H ω := by
  have ha := Measurable.mono p (MeasurableSpace.prod_mono
    (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl
  have he : Measurable (fun z : ℝ≥0 × ℝ => ((z.1, ω), z.2)) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hm : Measurable (fun z : ℝ≥0 × ℝ => H z.1 ω z.2) := ha.comp he
  exact size_clock hn H ω hm r T

end SHEG14.Selected

namespace SHEG14.Physical
open Unified
open scoped Unified.Conv

theorem physical_rate {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} {τ : Ω → ℝ≥0} {γ : ℝ} {n : ℕ} (hn : 0 < n)
    (p : Paths.PredictableField F.predictable u) (hg : 0 ≤ γ)
    (hs : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (T : ℝ≥0) (ω : Ω) :
    (∫⁻ q in (Ioc (0:ℝ≥0) T ×ˢ (univ : Set (ℝ × ℝ))),
      ‖q.2.2 • input T τ γ u q.1 ω q.2.1‖ₑ ^ (2:ℕ) ∂Selected.rate n) =
      2 * ∫⁻ z, Clock.power u (2*γ) ω z * energy T z.1 ^ (2:ℝ)
        ∂Clock.spaceTime (min T (τ ω)) := by
  have hp : Pred F (input T τ γ u) := stopped_pred (Conv.integrand_pred p T γ) hs
  rw [Selected.pred_clock hn hp, input,actual_energy p (by norm_num : (0:ℝ)<2) hg]

end SHEG14.Physical
