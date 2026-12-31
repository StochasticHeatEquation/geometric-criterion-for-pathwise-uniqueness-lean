import Unified.Local16.MassBias
import Unified.Local16.Left
import Unified.ClockStop
import Unified.Local16.UpperBound

/-! Relative amplitude for mass bias. At a zero denominator we take zero.
The relative jump identity under the original law is asserted only on
the positive left-mass region, including a crossing atom. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

def relative (A : Set ℝ) (ξ γ : ℝ) (X Y : Paths.Process Ω) (u v : Paths.Field Ω)
    (ω : Ω) (s : ℝ≥0) (y : ℝ) :=
  max (regularGap A ξ γ u v ω s y) 0 /
    (upperLeft (fun t w => massDifference X Y w t) (s,ω)).toReal

omit m in
theorem relative_nonneg (ω : Ω) (s : ℝ≥0) (y : ℝ) :
    0 ≤ relative A ξ γ X Y u v ω s y :=
  div_nonneg (le_max_right ..) ENNReal.toReal_nonneg

theorem relative_pred (ha : MeasurableSet A) (hx : JumpEquation D (shifted A ξ γ) μ X u)
    (hy : JumpEquation D (shifted A ξ γ) ν Y v) :
    Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => relative A ξ γ X Y u v p.1.2 p.1.1 p.2) := by
  have hm := Clock.measurable_mass
  have hz : Adapted F (fun t w => massDifference X Y w t) :=
    fun t => (hm.comp (hx.paths.adapted t)).sub (hm.comp (hy.paths.adapted t))
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h (w : Paths.Field Ω) (hw : Paths.PredictableField F.predictable w) :
      Measurable (fun p : (ℝ≥0 × Ω) × ℝ => shifted A ξ γ p.2 (w p.1.1 p.1.2 p.2)) := by
    have hv : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => w p.1.1 p.1.2 p.2) := hw
    exact (shifted_measurable ha ξ γ).comp
      (measurable_snd.prodMk (NNReal.continuous_coe.measurable.comp hv))
  exact (((h u hx.paths.predictable).sub (h v hy.paths.predictable)).max measurable_const).div
    ((upperLeft_pred hz).ennreal_toReal.comp measurable_fst)

theorem relative_jumps [F.IsComplete P] (hξ : 0 < ξ) (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) (d : ℝ) :
    ∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → 0 < p.1 →
      0 < Function.leftLim (massDifference X Y ω) p.1 →
      ratio X Y d p.1 ω = Function.leftLim (fun t => ratio X Y d t ω) p.1 *
        (1 + p.2.2 * relative A ξ γ X Y u v ω p.1 p.2.1) := by
  have hγ0 := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans hγ.1
  filter_upwards [ordered_mass_jumps hξ hγ hx hy ho,atom_order D hx.paths hy.paths ho,
    ratio_paths hx hy 1] with ω hj hu hc
  have hk : IsCadlag (massDifference X Y ω) := by simpa only [ratio,div_one] using hc
  intro p hp ht hpos
  have : (𝓝[<] p.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have he := leftLim_eq_of_tendsto (f := fun t => ratio X Y d t ω)
    ((hk.tendsto_nhdsLT_leftLim p.1).div_const d)
  have hg := (regular_gap_bounds (A := A) (u := u) (v := v) (ω := ω) (s := p.1)
    (y := p.2.1) hξ hγ0 hγ.2.le (hu p hp)).1
  have hl := upperLeft_eq (Z := fun t w => massDifference X Y w t) (ω := ω) hk ht
  rw [he,relative,max_eq_left hg,hl,ENNReal.toReal_ofReal hpos.le,ratio,
    sub_eq_iff_eq_add.mp (hj.1 p hp)]
  have alg (b z k : ℝ) (hb : 0 < b) :
      (z * k + b) / d = b / d * (1 + z * (k / b)) := by
    rw [div_eq_mul_inv _ d,div_eq_mul_inv _ d]
    field_simp
    ring
  exact alg _ _ _ hpos

omit m in
theorem relative_clock_bound (a : Index) {ω : Ω} {T : ℝ≥0}
    (hc : IsCadlag (massDifference X Y ω)) {b : ℝ} (hb : 0 < b)
    (hl : ∀ t ≤ T, b ≤ Function.leftLim (massDifference X Y ω) t) :
    amplitudeClock a (relative A ξ γ X Y u v) 0 T ω ≤
      amplitudeClock a (regularGap A ξ γ u v) 0 T ω / ENNReal.ofReal (b ^ a.val) := by
  have hn := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hb a.val)).ne'
  have ha := (zero_lt_one.trans a.property.1).le
  rw [amplitudeClock,amplitudeClock,div_eq_mul_inv,← lintegral_mul_const' _ _ hn]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [← lintegral_mul_const' _ _ hn]
  apply lintegral_mono
  intro y
  have hs := hl t ht.2
  have hp := hb.trans_le hs
  have he := upperLeft_eq (Z := fun t w => massDifference X Y w t) (ω := ω) hc ht.1
  have hi : |relative A ξ γ X Y u v ω t y| ≤ |regularGap A ξ γ u v ω t y| / b := by
    rw [abs_of_nonneg (relative_nonneg ..),relative,he,ENNReal.toReal_ofReal hp.le]
    exact div_le_div₀ (abs_nonneg _) (max_le (le_abs_self _) (abs_nonneg _)) hb hs
  dsimp only
  rw [Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs]
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hi) ha).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos hb, ENNReal.div_rpow_of_nonneg _ _ ha,
    ENNReal.ofReal_rpow_of_nonneg hb.le ha,div_eq_mul_inv]

/-- On the biased horizon the local positivity restriction in relative_jumps
holds simultaneously at all observed positive times. -/
theorem relative_under_bias [F.IsComplete P] [F.IsRightContinuous]
    (hA : Bornology.IsBounded A) (hξ : 0 < ξ) (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (hu : RootBound a P A ξ γ u)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    ∀ᵐ ω ∂Bias.law P (ratio X Y d) T,
      amplitudeClock a (relative A ξ γ X Y u v) 0 T ω < ∞ ∧
      ∀ p : Point, D.N ω {p} ≠ 0 → 0 < p.1 → p.1 ≤ T →
        ratio X Y d p.1 ω = Function.leftLim (fun t => ratio X Y d t ω) p.1 *
          (1 + p.2.2 * relative A ξ γ X Y u v ω p.1 p.2.1) := by
  have hac : Bias.law P (ratio X Y d) T ≪ P := withDensity_absolutelyContinuous _ _
  have hv := lower_root hξ hγ hx hy ho hu
  have hpos := (mass_bias hA hx hy hu hv ho hd he T).2.1
  filter_upwards [hpos,(relative_jumps hξ hγ hx hy ho d).filter_mono hac.ae_le,
    (gap_clock hA hx hy).filter_mono hac.ae_le,(ratio_paths hx hy 1).filter_mono hac.ae_le]
    with ω hw hj hg hc
  obtain ⟨b,hb,hl⟩ := hw
  have hk : IsCadlag (massDifference X Y ω) := by simpa only [ratio,div_one] using hc
  refine ⟨(relative_clock_bound a hk hb (fun t ht => (hl t ht).2)).trans_lt ?_,
    fun p hp ht hT => hj p hp ht (hb.trans_le (hl _ hT).2)⟩
  exact ENNReal.div_lt_top (hg T).ne (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hb _)).ne'

end Unified.Local16
