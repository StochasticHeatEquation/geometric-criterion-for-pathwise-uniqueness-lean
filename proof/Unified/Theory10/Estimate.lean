import Unified.Theory10.EquationField

open MeasureTheory ProbabilityTheory Set Filter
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
variable {X Y Z : ℝ≥0 → Ω → Space} {L : ℝ} (A : Heat) (hc : Multiplier F U c L)
    [F.IsComplete P] [F.IsRightContinuous] {G : Ω → ℝ × ℝ → ℝ}

include hu hb hc in
theorem stopped_reads (hτ : IsStoppingTime F τ)
    (hp : PredictableField F u) (hq : PredictableField F v)
    (hx : Square P S U (drive A S c u)) (hy : Square P S U (drive A S c v))
    (hz : Square P S U (drive A S c (stopField τ (u-v))))
    (hX : Jump Conv.basis D (drive A S c u) 0 S univ X)
    (hY : Jump Conv.basis D (drive A S c v) 0 S univ Y)
    (hZ : Jump Conv.basis D (drive A S c (stopField τ (u-v))) 0 S univ Z) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime S, (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω →
      X S ω p - Y S ω p = Z S ω p := by
  let w := stopField τ (u-v)
  have hw := (sub_pred hp hq).stopField hτ
  apply past_strip
  intro t ht x
  refine Unified.Couple.jump_before hτ (drive_pred A hc hp S) (drive_pred A hc hq S)
    (drive_pred A hc hw S) (jump_clock hu hb a (drive_supp A hc S u) hx)
    (jump_clock hu hb a (drive_supp A hc S v) hy)
    (jump_clock hu hb a (drive_supp A hc S w) hz) hX hY hZ (past t x) ?_ ?_
  · intro s ω y
    by_cases hs : 0 < s
    · by_cases he : (s : WithTop ℝ≥0) ≤ τ ω
      · simp only [drive,stopField,ite_eq_left hs,ite_eq_left (And.intro hs he),ite_eq_left he,Pi.sub_apply,
          mul_sub,sub_smul,inner_sub_right]
      simp only [drive,stopField,ite_eq_left hs,ite_eq_right he,ite_eq_right (mt And.right he),
        mul_zero,zero_smul,inner_zero_right]
    · have hh : s = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hs)
      subst s
      simp [drive]
  · intro s ω y hs
    exact ⟨past_drive A x c u S t s ω y hs,past_drive A x c v S t s ω y hs⟩

omit [F.IsComplete P] [IsProbabilityMeasure P] [F.IsRightContinuous] in
theorem output_power (hτ : IsStoppingTime F τ)
    (hp : PredictableField F u) (hq : PredictableField F v)
    (hx : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime S, slice u ω p = G ω p + X S ω p)
    (hy : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime S, slice v ω p = G ω p + Y S ω p)
    (he : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime S, (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω →
      X S ω p - Y S ω p = Z S ω p) :
    ∀ᵐ ω ∂P, power S univ (stopField τ (u-v)) ω ≤ ‖Z S ω‖ₑ ^ 2 := by
  let w := stopField τ (u-v)
  have hw := (sub_pred hp hq).stopField hτ
  filter_upwards [hx,hy,he] with ω h1 h2 h3
  have hl : eLpNorm (slice w ω) 2 (Clock.spaceTime S) ≤ ‖Z S ω‖ₑ := by
    rw [Lp.eNorm_def]
    refine le_trans ?_ (eLpNorm_mono_measure _ (show Clock.spaceTime S ≤ volume by
      rw [spaceTime_eq]; exact Measure.restrict_le_self))
    apply eLpNorm_mono_ae (slice_meas (show Pred F w from hw) ω).aestronglyMeasurable
    filter_upwards [h1,h2,h3] with p hX hY hZ
    unfold slice at hX hY
    simp only [w,slice,stopField,Pi.sub_apply]
    split
    · next h => rw [hX,hY,add_sub_add_left_eq_sub,hZ h.2]
    rw [norm_zero]
    exact norm_nonneg _
  have hpow := pow_le_pow_left₀ (by positivity) hl 2
  rw [norm_energy hw,← ENNReal.rpow_mul_natCast,show (1/(2:ℝ)) * (↑(2:ℕ):ℝ) = 1 by norm_num,
    ENNReal.rpow_one] at hpow
  rw [power_eq hw]
  exact hpow

include hu hb hm hc in
theorem stopped_under (hx : Under D (capMeasure D (upperBand a T hu hb hm)) A T c u G)
    (hy : Under D (capMeasure D (upperBand a T hu hb hm)) A T c v G) (n : ℕ) (hS : S ≤ T) :
    let Q := capMeasure D (upperBand a T hu hb hm)
    let w := stopField (pairStop u v n) (u-v)
    (∫⁻ ω, power S univ w ω ∂Q) ≤ capCost a M T U * ∫⁻ ω, power S U (drive A S c w) ω ∂Q := by
  intro Q w
  have ht := pair_stop hx.1 hy.1 n
  have hw : PredictableField F w := (sub_pred hx.1 hy.1).stopField ht
  have hfin := pair_bound hx.1 hy.1 n
  have hn : 2 * (n : ℝ≥0∞) + 2 * (n : ℝ≥0∞) ≠ ∞ := by finiteness
  have hW : Square P S univ w := by
    filter_upwards with ω
    have hmeas : Measurable (vecTest w ω) :=
      (vec_meas (H := w) hw).comp measurable_prodMk_left
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hmeas.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat]
    exact (hfin S ω).trans_lt (lt_top_iff_ne_top.mpr hn)
  have hf := drive_mem hu A hc hw hW le_rfl
  have hs := drive_supp A hc S w
  have hp := drive_pred A hc hw S
  obtain ⟨Z,hZ⟩ := jump_exists Conv.basis D hp MeasurableSet.univ (jump_clock hu hb a hs hf)
  obtain ⟨X,hX,eu⟩ := hx.2.2 S hS
  obtain ⟨Y,hY,ev⟩ := hy.2.2 S hS
  have hh := stopped_reads D hu hb A hc ht hx.1 hy.1
    (drive_mem hu A hc hx.1 hx.2.1 hS) (drive_mem hu A hc hy.1 hy.2.1 hS) hf hX hY hZ
  have hac := Measure.absolutelyContinuous_of_le_smul (cap_le D (upperBand a T hu hb hm))
  have hz := output_power ht hx.1 hy.1 eu ev (hac.ae_le hh)
  exact (lintegral_mono_ae hz).trans (full_bound D hu hb hm Conv.basis hS hp hs hf
    (drive_fin hu A hc hw hn (hfin S)) (univ_band D hs hZ))

include hu hb hm hc in
theorem stopped_estimate (hr : M ≤ R) (hx : Capped D A T U M c u G)
    (hy : Capped D A T U R c v G) (n : ℕ) (hS : S ≤ T) :
    let Q := capMeasure D (upperBand a T hu hb hm)
    let w := stopField (pairStop u v n) (u-v)
    (∫⁻ ω, power S univ w ω ∂Q) ≤ capCost a M T U * ∫⁻ ω, power S U (drive A S c w) ω ∂Q :=
  stopped_under D hu hb hm A hc (cap_under D hu hb hm A hc le_rfl hx)
    (cap_under D hu hb hm A hc hr hy) n hS

end Unified.Theory10
