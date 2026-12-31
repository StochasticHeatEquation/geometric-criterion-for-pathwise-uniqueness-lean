import Unified.Theory10.UniqueFull

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Stable Unified.Tail Unified.Theory10
open Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv

theorem extra_stop_power
    {Ω : Type*} (τ ρ : Ω → WithTop ℝ≥0) (w : ℝ≥0 → Ω → ℝ → ℝ) (S : ℝ≥0) (ω : Ω) :
    power S univ (stopField (τ ⊓ ρ) w) ω ≤ power S univ (stopField τ w) ω := by
  apply lintegral_mono
  intro p
  simp only [vecTest,stopField,Pi.inf_apply,le_inf_iff]
  split
  · next h => rw [if_pos ⟨h.1,h.2.1⟩]
  simp

/-- The driving convolution is stopped on a closed strip. The common
part of the two inputs only needs to agree on that same strip. -/
theorem causal_output_power
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {S : ℝ≥0} {τ : Ω → WithTop ℝ≥0}
    {u v : ℝ≥0 → Ω → ℝ → ℝ} {G H : Ω → ℝ × ℝ → ℝ}
    {X Y Z : ℝ≥0 → Ω → Space}
    (hτ : IsStoppingTime F τ)
    (hp : PredictableField F u) (hq : PredictableField F v)
    (hx : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime S, slice u ω p = G ω p + X S ω p)
    (hy : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime S, slice v ω p = H ω p + Y S ω p)
    (hg : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime S, (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω →
      G ω p = H ω p)
    (he : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime S, (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω →
      X S ω p - Y S ω p = Z S ω p) :
    ∀ᵐ ω ∂P, power S univ (stopField τ (u-v)) ω ≤ ‖Z S ω‖ₑ ^ 2 := by
  let w := stopField τ (u-v)
  have hw := (sub_pred hp hq).stopField hτ
  filter_upwards [hx,hy,he,hg] with ω h1 h2 h3 h4
  have hl : eLpNorm (slice w ω) 2 (Clock.spaceTime S) ≤ ‖Z S ω‖ₑ := by
    rw [Lp.eNorm_def]
    refine le_trans ?_ (eLpNorm_mono_measure _ (show Clock.spaceTime S ≤ volume by
      rw [spaceTime_eq]; exact Measure.restrict_le_self))
    apply eLpNorm_mono_ae (slice_meas (show Pred F w from hw) ω).aestronglyMeasurable
    filter_upwards [h1,h2,h3,h4] with p hX hY hZ hG
    unfold slice at hX hY
    simp only [w,slice,stopField,Pi.sub_apply]
    split
    · next h => rw [hX,hY,hG h.2,add_sub_add_left_eq_sub,hZ h.2]
    rw [norm_zero]
    exact norm_nonneg _
  have hpow := pow_le_pow_left₀ (by positivity) hl 2
  rw [norm_energy hw,← ENNReal.rpow_mul_natCast,show (1/(2:ℝ)) * (↑(2:ℕ):ℝ) = 1 by norm_num,
    ENNReal.rpow_one] at hpow
  rw [power_eq hw]
  exact hpow

theorem causal_stopped_estimate
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {T S : ℝ≥0} {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U) {M : ℝ} (hm : 0 < M)
    (A : Heat) {c u v : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ} (hc : Multiplier F U c L)
    {G H : Ω → ℝ × ℝ → ℝ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    (hx : Under D (capMeasure D (upperBand a T hu hb hm)) A T c u G)
    (hy : Under D (capMeasure D (upperBand a T hu hb hm)) A T c v H)
    (hg : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime S, (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω →
      G ω p = H ω p)
    (n : ℕ) (hS : S ≤ T) :
    let Q := capMeasure D (upperBand a T hu hb hm)
    let w := stopField (pairStop u v n ⊓ τ) (u-v)
    (∫⁻ ω, power S univ w ω ∂Q) ≤ capCost a M T U * ∫⁻ ω, power S U (drive A S c w) ω ∂Q := by
  intro Q w
  have ht : IsStoppingTime F (pairStop u v n ⊓ τ) := (pair_stop hx.1 hy.1 n).min hτ
  have hw : PredictableField F w := (sub_pred hx.1 hy.1).stopField ht
  have hfin (s : ℝ≥0) (ω : Ω) : power s univ w ω ≤ 2 * (n : ℝ≥0∞) + 2 * (n : ℝ≥0∞) :=
    (extra_stop_power _ _ _ s ω).trans (pair_bound hx.1 hy.1 n s ω)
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
  have hga : ∀ᵐ ω ∂Q, ∀ᵐ p ∂Clock.spaceTime S,
      (p.1.toNNReal : WithTop ℝ≥0) ≤ (pairStop u v n ⊓ τ) ω → G ω p = H ω p := by
    filter_upwards [hac.ae_le hg] with ω h
    filter_upwards [h] with p hp' hl
    exact hp' (hl.trans (inf_le_right : pairStop u v n ω ⊓ τ ω ≤ τ ω))
  have hz := causal_output_power ht hx.1 hy.1 eu ev hga (hac.ae_le hh)
  exact (lintegral_mono_ae hz).trans (full_bound D hu hb hm Conv.basis hS hp hs hf
    (drive_fin hu A hc hw hn (hfin S)) (univ_band D hs hZ))

end SHEUnified.R2
