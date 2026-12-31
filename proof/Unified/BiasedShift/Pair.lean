import Unified.BiasedShift.Finite
import Unified.Local16.MassBias
import Unified.Local16.Relative

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
namespace Unified.BiasedShift
open Unified.Local16 ClockRoot Window05

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ μlower : FiniteMeasure ℝ}
  {α γ : ℝ} {c : Scheme α} {d : Driver P F α}

def relativeScheme (c : Scheme α) (γ : ℝ) (X Y : Paths.Process Ω) (u v : Paths.Field Ω)
    (t : ℝ≥0) (ω : Ω) (y : ℝ) :=
  max ((amplitude c γ u t ω y : ℝ) - (amplitude c γ v t ω y : ℝ)) 0 /
    (upperLeft (fun t w => massDifference X Y w t) (t,ω)).toReal

theorem massGap_adapted (hx : Adapted F X) (hy : Adapted F Y) :
    Adapted F (fun t ω => massDifference X Y ω t) := by
  intro t
  exact (Clock.measurable_mass.comp (hx t)).sub (Clock.measurable_mass.comp (hy t))

theorem relativeScheme_pred (hx : SchemePath d c γ μ X u) (hy : SchemePath d c γ μlower Y v) :
    Unified.Tail.Pred F (relativeScheme c γ X Y u v) := by
  obtain ⟨_,_,hX⟩ := Window05.original_inputs hx
  obtain ⟨_,_,hY⟩ := Window05.original_inputs hy
  letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hgX := NNReal.continuous_coe.measurable.comp (amplitude_pred c γ hX.predictable)
  have hgY := NNReal.continuous_coe.measurable.comp (amplitude_pred c γ hY.predictable)
  exact ((hgX.sub hgY).max measurable_const).div
    (((upperLeft_pred (massGap_adapted hX.adapted hY.adapted)).ennreal_toReal).comp measurable_fst)

theorem relativeScheme_nonneg (c : Scheme α) (γ : ℝ) (X Y : Paths.Process Ω) (u v : Paths.Field Ω)
    (t : ℝ≥0) (ω : Ω) (y : ℝ) : 0 ≤ relativeScheme c γ X Y u v t ω y :=
  div_nonneg (le_max_right ..) ENNReal.toReal_nonneg

theorem scheme_massGap_cadlag (hx : SchemePath d c γ μ X u) (hy : SchemePath d c γ μlower Y v) :
    ∀ᵐ ω ∂P, IsCadlag (massDifference X Y ω) := by
  obtain ⟨_,_,hX⟩ := Window05.original_inputs hx
  obtain ⟨_,_,hY⟩ := Window05.original_inputs hy
  have hm := NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω:=ℝ))
  filter_upwards [hX.cadlag,hY.cadlag] with ω h k
  exact (h.continuous_comp hm).sub (k.continuous_comp hm)

theorem scheme_ratio_martingale (hx : SchemePath d c γ μ X u) (hy : SchemePath d c γ μlower Y v) (m : ℝ) :
    Martingale (ratio X Y m) F P := by
  have hEq : ratio X Y m = m⁻¹ • (fun t ω => massDifference X Y ω t) := by
    funext t ω
    simp [ratio,div_eq_inv_mul]
  rw [hEq]
  exact ((regularized_bounds hx (B:=μ.mass) le_rfl).1.heat.martingale.sub
    (regularized_bounds hy (B:=μlower.mass) le_rfl).1.heat.martingale).smul _

theorem scheme_ratio_initial (hx : SchemePath d c γ μ X u) (hy : SchemePath d c γ μlower Y v)
    {m : ℝ} (hm : 0 < m) (he : (μ.mass:ℝ)-(μlower.mass:ℝ)=m) :
    ∀ᵐ ω ∂P, ratio X Y m 0 ω = 1 := by
  obtain ⟨_,_,hX⟩ := Window05.original_inputs hx
  obtain ⟨_,_,hY⟩ := Window05.original_inputs hy
  filter_upwards [hX.initial,hY.initial] with ω h k
  rw [ratio,massDifference,h,k,he,div_self hm.ne']

theorem scheme_biased_mass (hx : SchemePath d c γ μ X u) (hy : SchemePath d c γ μlower Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    {m : ℝ} (hm : 0 < m) (he : (μ.mass:ℝ)-(μlower.mass:ℝ)=m) (T : ℝ≥0) :
    let Q := Bias.law P (ratio X Y m) T
    IsProbabilityMeasure Q ∧ Q ≪ P ∧
    (∀ᵐ ω ∂Q, ∃ b : ℝ, 0 < b ∧ ∀ t ≤ T, b ≤ massDifference X Y ω t ∧
      b ≤ Function.leftLim (massDifference X Y ω) t) := by
  intro Q
  have hM := scheme_ratio_martingale hx hy m
  have hn := ratio_nonneg ho hm
  have h0 := scheme_ratio_initial hx hy hm he
  have hc := scheme_massGap_cadlag hx hy
  have hcZ : ∀ᵐ ω ∂P, IsCadlag (fun t => ratio X Y m t ω) :=
    hc.mono fun ω h => h.continuous_comp (continuous_id.div_const m)
  have hQ : Q ≪ P := withDensity_absolutelyContinuous _ _
  refine ⟨Bias.probability hM hn h0 T,hQ,?_⟩
  filter_upwards [Bias.positive hM hn hcZ h0 T,hQ.ae_le hc] with ω hw hk
  obtain ⟨b,hb,hb'⟩ := hw
  have hl (t) (ht : t ≤ T) := (le_div_iff₀ hm).mp (hb' t ht).1
  refine ⟨b*m,mul_pos hb hm,fun t ht => ⟨hl t ht,?_⟩⟩
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with rfl|ht'
  · rw [leftLim_eq_of_isBot (show IsBot (0:ℝ≥0) from isBot_bot)]
    exact hl _ ht
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht'⟩
  exact ge_of_tendsto (hk.tendsto_nhdsLT_leftLim t)
    (mem_of_superset (self_mem_nhdsWithin (s:=Iio t)) fun q h => hl q ((show q < t from h).le.trans ht))

theorem relativeScheme_clock_finite (h : Range α γ)
    (hx : SchemePath d c γ μ X u) (hy : SchemePath d c γ μlower Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    {m : ℝ} (hm : 0 < m) (he : (μ.mass:ℝ)-(μlower.mass:ℝ)=m) (T : ℝ≥0) :
    ∀ᵐ ω ∂Bias.law P (ratio X Y m) T,
      Unified.Tail.clock α 0 T (relativeScheme c γ X Y u v) ω ≠ ∞ := by
  let Q := Bias.law P (ratio X Y m) T
  obtain ⟨_,hQ,hpos⟩ := scheme_biased_mass hx hy ho hm he T
  filter_upwards [hpos,hQ.ae_le (scheme_massGap_cadlag hx hy),hQ.ae_le (regularized_global_clock hx)] with ω hh hc hfin
  obtain ⟨b,hb,hb'⟩ := hh
  have he1 : ∀ t ∈ Ioc (0:ℝ) (T:ℝ), ∀ y,
      ‖relativeScheme c γ X Y u v t.toNNReal ω y‖ₑ^α ≤
        ENNReal.ofReal b⁻¹ ^α * ‖scalar (amplitude c γ u) t.toNNReal ω y‖ₑ^α := by
    intro t ht y
    have hleft := (hb' t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)).2
    have hpos := hb.trans_le hleft
    have hR : relativeScheme c γ X Y u v t.toNNReal ω y ≤ (amplitude c γ u t.toNNReal ω y : ℝ)/b := by
      unfold relativeScheme
      rw [upperLeft_eq hc (Real.toNNReal_pos.mpr ht.1),ENNReal.toReal_ofReal hpos.le]
      exact div_le_div₀ (NNReal.coe_nonneg _) (max_le (sub_le_self _ (NNReal.coe_nonneg _)) (NNReal.coe_nonneg _)) hb hleft
    rw [← ofReal_norm,Real.norm_of_nonneg (relativeScheme_nonneg ..),scalar,← ofReal_norm,
      Real.norm_of_nonneg (NNReal.coe_nonneg _),← ENNReal.mul_rpow_of_nonneg _ _ (a_pos h).le,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hb.le),mul_comm b⁻¹,← div_eq_mul_inv]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hR) (a_pos h).le
  have hle : Unified.Tail.clock α 0 T (relativeScheme c γ X Y u v) ω ≤
      ENNReal.ofReal b⁻¹ ^α * Unified.Tail.clock α 0 T (scalar (amplitude c γ u)) ω := by
    unfold Unified.Tail.clock
    rw [NNReal.coe_zero,← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (a_pos h).le ENNReal.ofReal_ne_top)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (a_pos h).le ENNReal.ofReal_ne_top)]
    exact lintegral_mono (he1 t ht)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (a_pos h).le ENNReal.ofReal_ne_top)
    (hfin T).2.2.ne) hle

end Unified.BiasedShift
