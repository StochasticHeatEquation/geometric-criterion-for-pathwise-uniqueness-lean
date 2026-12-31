import Unified.Local16.CrossProbability
import Unified.Local16.Levels
import Unified.Local16.RegularRoot

/-! First passage of log D to a positive level, including a continuous hit.
A strict overshoot at the first passage forces a jump at the passage time. -/
open MeasureTheory Set Filter Topology Real Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} [F.IsComplete P] [F.IsRightContinuous]

def logHit (Z : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (b : ℝ) : Set Ω :=
  {ω | ∃ t ≤ T, b ≤ log (Z t ω)}

def firstOvershoot (Z : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (b w : ℝ) : Set Ω :=
  {ω | ∃ t ≤ T, (∀ s < t, log (Z s ω) < b) ∧ b+w < log (Z t ω)}

theorem first_overshoot_probability
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    ∀ᵐ b : ℝ ∂volume, 0 < b → ∀ w : ℝ, 0 ≤ w →
      Q (firstOvershoot Z T b w) ≤ ENNReal.ofReal (exp (-(a.val-1)*w)) * Q (logHit Z T b) := by
  intro Z Q
  have hu := regularized_root ha (hA.measure_lt_top (μ := volume)).ne hξ
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1) hγ.2 hx
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hv := lower_root hξ hγ hx hy ho hu
  have hm := ratio_martingale hA hx hy hu hv d
  have had : Adapted F Z := fun t => (hm.1 t).measurable
  filter_upwards [typical_levels D had (ratio_paths hx hy d) hac] with b hl hb w hw
  refine le_trans ?_ ((gapCross_probability ha hA hξ hγ hx hy hu ho hd he b hw T).trans
    (mul_le_mul_right (measure_mono ?_) _))
  · apply measure_mono_ae
    filter_upwards [hl,(mass_bias hA hx hy hu hv ho hd he T).2.1,
      (ratio_initial hx hy hd he).filter_mono hac.ae_le,
      (ratio_paths hx hy d).filter_mono hac.ae_le,
      (ratio_paths hx hy 1).filter_mono hac.ae_le,
      (ordered_mass_jumps hξ hγ hx hy ho).filter_mono hac.ae_le] with ω havoid hp h₀ hc hc' hj hω
    obtain ⟨t,hT,hs,ht⟩ := hω
    obtain ⟨r,hr,hr'⟩ := hp
    have hpos (s) (h : s ≤ T) : 0 < Z s ω := div_pos (hr.trans_le (hr' s h).1) hd
    have ht' : 0 < t := by
      by_contra! h
      have heq : t = 0 := nonpos_iff_eq_zero.mp h
      have hz : Z 0 ω = 1 := h₀
      rw [heq,hz,Real.log_one] at ht
      exact (add_pos_of_pos_of_nonneg hb hw).not_gt ht
    have hpre (s) (h : s < t) : Z s ω ≤ exp b :=
      ((Real.log_lt_iff_lt_exp (hpos s (h.le.trans hT))).mp (hs s h)).le
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht'⟩
    have hleft : Function.leftLim (fun s => Z s ω) t ≤ exp b :=
      le_of_tendsto (hc.tendsto_nhdsLT_leftLim t) (eventually_mem_nhdsWithin.mono hpre)
    have hbig := (Real.lt_log_iff_exp_lt (hpos t hT)).mp ht
    have hatom : ∃ p : Point, p.1 = t ∧ D.N ω {p} ≠ 0 := by
      by_contra! hn
      have hk : IsCadlag (massDifference X Y ω) := by simpa only [ratio,div_one] using hc'
      rw [leftLim_eq_of_tendsto (f := fun s => Z s ω) ((hk.tendsto_nhdsLT_leftLim t).div_const d),
        ← sub_eq_zero.mp (hj.2.1 t ht' hn)] at hleft
      exact (hleft.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right hw))).not_gt hbig
    obtain ⟨p,rfl,hn⟩ := hatom
    exact ⟨p,hn,ht',hT,hpre,hleft.lt_of_ne (havoid p hn ht'),hbig⟩
  · rintro ω ⟨p,_,_,hT,_,_,hg⟩
    rw [add_zero] at hg
    exact ⟨p.1,hT,((Real.lt_log_iff_exp_lt ((exp_pos b).trans hg)).mpr hg).le⟩

end Unified.Local16
