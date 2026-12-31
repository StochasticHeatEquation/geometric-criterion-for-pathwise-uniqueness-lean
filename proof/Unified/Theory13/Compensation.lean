import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Process.Predictable

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Unified.Theory13

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {dt : Measure ℝ≥0} [IsFiniteMeasure dt] {K : Measure ℝ}

abbrev Point := ℝ≥0 × ℝ × ℝ
abbrev Test (Ω : Type*) := (ℝ≥0 × Ω) × ℝ × ℝ → ℝ≥0∞

def raw (N : Ω → Measure Point) (g : Test Ω) (ω : Ω) :=
  ∫⁻ p, g ((p.1, ω), p.2) ∂N ω

/-- Definition of the predictable compensator on a fixed time horizon.
K is the restriction of κ to [ε,∞), dt the restriction of time to (0,t].
The site input N is restricted to the same horizon and marks. -/
def HasCompensator (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (dt : Measure ℝ≥0) (K : Measure ℝ) (N : Ω → Measure Point) : Prop :=
  ∀ g : Test Ω, Measurable[F.predictable.prod inferInstance] g →
    AEMeasurable (raw N g) P ∧
    (∫⁻ ω, raw N g ω ∂P) =
      ∫⁻ ω, ∫⁻ s, ∫⁻ z, ∫⁻ a, g ((s,ω),z,a) ∂volume ∂K ∂dt ∂P

/-- A stopped rate is zero after the crossing, not at the crossing.
The strict lower bound on a excludes even an atom at a = 0. -/
def accepted (q : ℝ≥0 × Ω → ℝ) : Test Ω := fun p =>
  if 0 < p.2.2 ∧ p.2.2 ≤ q p.1 then ENNReal.ofReal p.2.1 else 0

theorem accepted_pred {q : ℝ≥0 × Ω → ℝ} (hq : Measurable[F.predictable] q) :
    Measurable[F.predictable.prod inferInstance] (accepted q) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ha : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => p.2.2) := measurable_snd.snd
  have hz : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => p.2.1) := measurable_snd.fst
  have ha0 : MeasurableSet {p : (ℝ≥0 × Ω) × ℝ × ℝ | 0 < p.2.2} :=
    measurableSet_lt measurable_const ha
  exact Measurable.ite (ha0.inter (measurableSet_le ha (hq.comp measurable_fst)))
    hz.ennreal_ofReal measurable_const

omit mΩ in
theorem mark_integral (q : ℝ≥0 × Ω → ℝ) (p : ℝ≥0 × Ω) (z : ℝ) :
    (∫⁻ a, accepted q (p,z,a)) = ENNReal.ofReal z * ENNReal.ofReal (q p) := by
  have h : (fun a => accepted q (p,z,a)) =
      (Ioc 0 (q p)).indicator (fun _ => ENNReal.ofReal z) := by
    funext a
    simp [accepted, Set.indicator, Set.mem_Ioc]
  rw [h, lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc, sub_zero]

def loss (dt : Measure ℝ≥0) (b : ℝ) (q : ℝ≥0 × Ω → ℝ) (ω : Ω) :=
  ∫ s, b * q (s,ω) ∂dt

variable {N : Ω → Measure Point} {q : ℝ≥0 × Ω → ℝ} {b B : ℝ}

/-- Only a first moment of marks is used. In particular the raw sum
includes unbounded overshoot marks and its finiteness is a conclusion. -/
theorem compensate (hN : HasCompensator P F dt K N)
    (hk : Integrable (fun z : ℝ => z) K) (hz : ∀ᵐ z ∂K, 0 ≤ z)
    (hb : b = ∫ z, z ∂K) (hq : Measurable[F.predictable] q)
    (hbound : ∀ p, 0 ≤ q p ∧ q p ≤ B) :
    (∀ᵐ ω ∂P, raw N (accepted q) ω < ∞) ∧
    Integrable (fun ω => (raw N (accepted q) ω).toReal) P ∧
    Integrable (loss dt b q) P ∧
    (∫ ω, (raw N (accepted q) ω).toReal ∂P) = ∫ ω, loss dt b q ω ∂P := by
  have hp : 0 ≤ b := hb.symm ▸ integral_nonneg_of_ae hz
  have hq' : Measurable q := hq.mono
    (measurableSpace_le_predictable_of_measurableSet
      (fun _ h => (measurableSet_singleton _).prod (F.le _ _ h))
      (fun _ _ h => measurableSet_Ioi.prod (F.le _ _ h))) le_rfl
  have hm : Measurable (fun p => b * q p) := measurable_const.mul hq'
  have hn (p) := mul_nonneg hp (hbound p).1
  have hi (ω : Ω) : Integrable (fun s => b * q (s,ω)) dt := by
    refine (integrable_const (μ := dt) (b * B)).mono'
      (hm.comp measurable_prodMk_right).aestronglyMeasurable ?_
    exact ae_of_all _ fun s => by
      rw [Real.norm_of_nonneg (hn (s,ω))]
      exact mul_le_mul_of_nonneg_left (hbound _).2 hp
  have hl (ω) : 0 ≤ loss dt b q ω := integral_nonneg fun s => hn (s,ω)
  have hi' : Integrable (loss dt b q) P := by
    refine (integrable_const (μ := P) (∫ _s, b * B ∂dt)).mono'
      hm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_of_nonneg (hl ω)]
    exact integral_mono (hi ω) (integrable_const _) fun s =>
      mul_le_mul_of_nonneg_left (hbound (s,ω)).2 hp
  obtain ⟨hmN, he⟩ := hN _ (accepted_pred hq)
  have hmean : (∫⁻ ω, raw N (accepted q) ω ∂P) = ENNReal.ofReal (∫ ω, loss dt b q ω ∂P) := by
    rw [he, ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hl)]
    refine lintegral_congr fun ω => ?_
    unfold loss
    rw [ofReal_integral_eq_lintegral_ofReal (hi ω) (ae_of_all _ fun s => hn (s,ω))]
    refine lintegral_congr fun s => ?_
    simp_rw [mark_integral]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hp,
      hb, ofReal_integral_eq_lintegral_ofReal hk hz]
  have hf := hmean.trans_ne ENNReal.ofReal_ne_top
  have hfinite := ae_lt_top' hmN hf
  refine ⟨hfinite, integrable_toReal_of_lintegral_ne_top hmN hf, hi', ?_⟩
  rw [integral_toReal hmN hfinite, hmean, ENNReal.toReal_ofReal (integral_nonneg hl)]

#print axioms compensate
end Unified.Theory13
