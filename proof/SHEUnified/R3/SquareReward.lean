import SHEUnified.R3.SquareRates
import SHEUnified.R3.ActualIntensity

open MeasureTheory Set Unified.Theory14 Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R3

variable {Ω : Type} {D : Finset ℤ} {L : Model D}

def squareReward (L : Model D) (S : ℝ≥0 × Ω → ℝ) (a : (ℝ≥0 × Ω) × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (discount L a.1.1 * (2 * S a.1 * a.2 + a.2 ^ 2))

def squareDebit (L : Model D) (S q : ℝ≥0 × Ω → ℝ) (p : ℝ≥0 × Ω) : ℝ :=
  discount L p.1 * (2 * S p * cutFirst L + cutSecond L) * q p

def squarePaid (L : Model D) (N : Ω → Measure Raw) (S q : ℝ≥0 × Ω → ℝ) (ω : Ω) :=
  (Unified.Theory13.raw N (thinTest q (squareReward L S)) ω).toReal

def squareDue (L : Model D) (T : ℝ≥0) (S q : ℝ≥0 × Ω → ℝ) (ω : Ω) :=
  ∫ t, squareDebit L S q (t,ω) ∂dt T

theorem reward_nonnegative (L : Model D) {s z : ℝ} (hs : 0 ≤ s) (hz : 0 ≤ z) (t : ℝ≥0) :
    0 ≤ discount L t * (2 * s * z + z ^ 2) :=
  mul_nonneg (discount_mem L t).1.le (add_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) hs) hz) (sq_nonneg z))

theorem reward_mark_moment (hκ : Integrable (fun z : ℝ => z ^ 2) (L.κ.restrict (Ioi 0)))
    (S q : ℝ≥0 × Ω → ℝ) (p : ℝ≥0 × Ω) (hs : 0 ≤ S p) :
    (∫⁻ z, squareReward L S (p,z) * ENNReal.ofReal (q p) ∂L.κ.restrict (Ici L.ε)) =
      ENNReal.ofReal (squareDebit L S q p) := by
  have hi := (cut_moments hκ L.hε).2.1
  have hj : Integrable (fun z => 2 * S p * z + z ^ 2) (L.κ.restrict (Ici L.ε)) :=
    (L.moment.const_mul _).add hi
  have hm : Integrable (fun z => discount L p.1 * (2 * S p * z + z ^ 2))
      (L.κ.restrict (Ici L.ε)) := hj.const_mul _
  have hp : ∀ᵐ z ∂L.κ.restrict (Ici L.ε), 0 ≤ discount L p.1 * (2 * S p * z + z ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with z hz
    exact reward_nonnegative L hs (L.hε.le.trans hz) p.1
  have hd : 0 ≤ discount L p.1 * (2 * S p * cutFirst L + cutSecond L) :=
    mul_nonneg (discount_mem L _).1.le (add_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) hs) (cutFirst_nonneg L)) (cutSecond_nonneg L))
  have he : (∫ z in Ici L.ε, discount L p.1 * (2 * S p * z + z ^ 2) ∂L.κ) =
      discount L p.1 * (2 * S p * cutFirst L + cutSecond L) := by
    rw [integral_const_mul,integral_add (L.moment.const_mul _) hi,integral_const_mul] <;> rfl
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,squareDebit,ENNReal.ofReal_mul hd,
    ← he,ofReal_integral_eq_lintegral_ofReal hm hp] <;> rfl

variable [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {S q : ℝ≥0 × Ω → ℝ}

theorem reward_pred (L : Model D) (hs : Measurable[F.predictable] S) :
    Measurable[F.predictable.prod inferInstance] (squareReward L S) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hd : Measurable (fun p : ℝ≥0 × Ω => discount L p.1) :=
    (Real.measurable_exp.comp (measurable_const.mul
      (NNReal.continuous_coe.measurable.comp (SheTheorem.Picard.predictable_time (F := F)))))
  exact ((hd.comp measurable_fst).mul (((measurable_const.mul
    (hs.comp measurable_fst)).mul measurable_snd).add (measurable_snd.pow_const 2))).ennreal_ofReal

theorem debit_pred (L : Model D) (hs : Measurable[F.predictable] S)
    (hq : Measurable[F.predictable] q) : Measurable[F.predictable] (squareDebit L S q) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hd : Measurable (fun p : ℝ≥0 × Ω => discount L p.1) :=
    Real.measurable_exp.comp (measurable_const.mul
      (NNReal.continuous_coe.measurable.comp (SheTheorem.Picard.predictable_time (F := F))))
  exact (hd.mul (((measurable_const.mul hs).mul measurable_const).add measurable_const)).mul hq

theorem debit_bound (L : Model D) {R B : ℝ} (hs : ∀ p, 0 ≤ S p ∧ S p ≤ R)
    (hq : ∀ p, 0 ≤ q p ∧ q p ≤ B) (p : ℝ≥0 × Ω) :
    0 ≤ squareDebit L S q p ∧
    squareDebit L S q p ≤ (2 * R * cutFirst L + cutSecond L) * B := by
  have hf := cutFirst_nonneg L
  have hg := cutSecond_nonneg L
  have hp := (hs p).1
  have hc : 0 ≤ 2 * S p * cutFirst L + cutSecond L := by positivity
  have hc' : 2 * S p * cutFirst L + cutSecond L ≤ 2 * R * cutFirst L + cutSecond L :=
    add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hs p).2 (by norm_num : (0 : ℝ) ≤ 2)) hf) le_rfl
  have hd := discount_mem L p.1
  exact ⟨mul_nonneg (mul_nonneg hd.1.le hc) (hq p).1,
    mul_le_mul ((mul_le_of_le_one_left hc hd.2).trans hc') (hq p).2 (hq p).1 (hc.trans hc')⟩

end SHEUnified.R3
