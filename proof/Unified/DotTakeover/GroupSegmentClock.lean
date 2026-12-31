import Unified.DotTakeover.GroupSegmentActual

/- Work at the actual terminal time 2. A positive lower bound on the
   mass ratio at all times gives a lower bound on the left mass at all
   positive times. The positive part of the regularized gap is bounded
   by the actual upper amplitude. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.DotTakeover.Segment
open Unified.Local17.Physical (FM focus moment focus_probe centered moment_meas)
variable {Ω : Type*} {Y : Paths.Process Ω} {k c p K C D s δ x : ℝ} {J i l : ℕ}

open Unified.Local16 Unified.Couple Unified.Stable
open Unified.Local16.ClockRoot (Driver)
open SHEClosed.Conditional (Scheme)
open SHEClosed.Joint (scaling)
variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a γ ξ d : ℝ} {S : Set ℝ}
    {X : Paths.Process Ω} {u y : Paths.Field Ω} {μ ν : FM}
    {R : Ω → ℝ≥0 → ℝ → ℝ}


open SHEClosed.Actual (amplitude amplitude_pred)

theorem accrued_eq (Z : Driver P F a) (R : Ω → ℝ≥0 → ℝ → ℝ) (t : ℝ≥0) (w : Ω) :
    accrued Z R t w = (Tail.clock a 0 t (fun s w z => R w s z) w).toReal := by
  cases Z with
  | white W =>
    change (pathEnergy (fun r w z => R w r z) t w).toReal = _
    simp only [Tail.clock,NNReal.coe_zero,pathEnergy,spatialEnergy,ENNReal.rpow_two,eNorm_pow]
  | @marked α D =>
    change (amplitudeClock α R 0 t w).toReal = _
    exact congrArg ENNReal.toReal (amplitudeClock_eq α (fun r w z => R w r z) 0 t w)

variable [F.IsComplete P] [F.IsRightContinuous]
    {Z : Driver P F a} {scheme : Scheme a}

theorem path_range (hx : SchemePath Z scheme γ μ X u) : 0 < a ∧ 0 < γ := by
  have h : 0 < a ∧ 1/a ≤ γ := by
    cases Z with
    | white W =>
      change SHEClosed.Actual.Tight.Series.WhitePath W scheme γ μ X u at hx
      exact ⟨by norm_num,hx.range.1⟩
    | @marked α D =>
      change SHEClosed.Actual.Tight.Series.MarkedPath D scheme γ μ X u at hx
      exact ⟨zero_lt_one.trans α.property.1,hx.range.1⟩
  exact ⟨h.1,(one_div_pos.mpr h.1).trans_le h.2⟩

theorem bias_left (hx : SchemePath Z scheme γ μ X u)
    (hy : SchemePath Z scheme γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ) - (ν.mass:ℝ) = d) :
    ∀ᵐ w ∂biased P X Y d, IsCadlag (massDifference X Y w) ∧
      ∃ b : ℝ, 0 < b ∧ ∀ t ∈ Ioc (0:ℝ≥0) 2, b ≤ Function.leftLim (massDifference X Y w) t := by
  have hc : ∀ᵐ w ∂P, IsCadlag (massDifference X Y w) := by
    have hm := NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω:=ℝ))
    filter_upwards [(path_data hx).cadlag,(path_data hy).cadlag] with w h k
    exact (h.continuous_comp hm).sub (k.continuous_comp hm)
  have h0 : ∀ᵐ w ∂P, ratio X Y d 0 w = 1 := by
    filter_upwards [(path_data hx).initial,(path_data hy).initial] with w h k
    rw [ratio,massDifference,h,k,he,div_self hd.ne']
  have hpos := Bias.positive (bias_martingale hx hy d) (ratio_nonneg ho hd)
    (hc.mono fun _ h => h.continuous_comp (continuous_id.div_const d)) h0 2
  have ac : biased P X Y d ≪ P := withDensity_absolutelyContinuous _ _
  filter_upwards [hpos,hc.filter_mono ac.ae_le] with w hw hk
  obtain ⟨b,hb,h⟩ := hw
  refine ⟨hk,b*d,mul_pos hb hd,?_⟩
  intro t ht
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht.1⟩
  apply ge_of_tendsto (hk.tendsto_nhdsLT_leftLim t)
  filter_upwards [self_mem_nhdsWithin (s := Iio t)] with s hs
  exact (le_div_iff₀ hd).mp (h s ((show s < t from hs).le.trans ht.2)).1

theorem upper_energy (hx : SchemePath Z scheme γ μ X u) :
    ∀ᵐ w ∂P, Tail.clock a 0 2 (ClockRoot.scalar (amplitude scheme γ u)) w < ∞ := by
  have hp := amplitude_pred scheme γ (path_data hx).predictable
  filter_upwards [(regularized_bounds hx (le_refl μ.mass)).1.energy.paths] with w hw
  have h := (hw 2).1
  rw [ClockRoot.tail_clock hp]
  rw [← RegularizedBounds.window] at h
  exact h

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem shifted_read (hξ : 0 < ξ) (hS : OrdConnected S)
    (hb : a < 2 → Bornology.IsBounded S) (hf : a = 2 → S = univ)
    (hg : 0 ≤ γ) (u : Paths.Field Ω) (w : Ω) (t : ℝ≥0) (z : ℝ) :
    shifted S ξ γ z (u t w z) =
    ClockRoot.scalar (amplitude (.regularized ξ hξ S hS hb hf) γ u) t w z := by
  have hn := NNReal.coe_nonneg (u t w z)
  have hp := sub_nonneg.mpr (Real.rpow_le_rpow hξ.le (le_add_of_nonneg_left hn) hg)
  by_cases hz : z ∈ S
  · simp only [shifted,indicator_of_mem hz,max_eq_right hn,ClockRoot.scalar,SHEClosed.Actual.amplitude,
      ite_eq_left hz,Real.coe_toNNReal _ hp]
  simp [shifted,hz,ClockRoot.scalar,SHEClosed.Actual.amplitude]

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem relative_bound (hξ : 0 < ξ) (hS : OrdConnected S)
    (hb : a < 2 → Bornology.IsBounded S) (hf : a = 2 → S = univ)
    (ha : 0 < a) (hg : 0 < γ) {w : Ω} (hc : IsCadlag (massDifference X Y w))
    {b : ℝ} (hpos : 0 < b) (hl : ∀ t ∈ Ioc (0:ℝ≥0) 2, b ≤ Function.leftLim (massDifference X Y w) t) :
    Tail.clock a 0 2 (fun s w z => relative S ξ γ X Y u y w s z) w ≤
      Tail.clock a 0 2 (ClockRoot.scalar (amplitude (.regularized ξ hξ S hS hb hf) γ u)) w /
        ENNReal.ofReal (b^a) := by
  have hn := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hpos a)).ne'
  rw [Tail.clock,Tail.clock,div_eq_mul_inv,← lintegral_mul_const' _ _ hn]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have ht : r.toNNReal ∈ Ioc (0:ℝ≥0) 2 := by
    have hp : 0 < r := by simpa using hr.1
    exact ⟨Real.toNNReal_pos.mpr hp,NNReal.coe_le_coe.mp
      (by rw [Real.coe_toNNReal _ hp.le]; exact hr.2)⟩
  rw [← lintegral_mul_const' _ _ hn]
  apply lintegral_mono
  intro z
  let c := Scheme.regularized ξ hξ S hS hb hf
  let t := r.toNNReal
  have hu : 0 ≤ ClockRoot.scalar (amplitude c γ u) t w z := NNReal.coe_nonneg _
  have hy : 0 ≤ ClockRoot.scalar (amplitude c γ y) t w z := NNReal.coe_nonneg _
  have he := upperLeft_eq (Z:=fun s w => massDifference X Y w s) (ω:=w) hc ht.1
  have hi : |relative S ξ γ X Y u y w t z| ≤ |ClockRoot.scalar (amplitude c γ u) t w z| / b := by
    rw [abs_of_nonneg (relative_nonneg ..),abs_of_nonneg hu,relative,he,
      ENNReal.toReal_ofReal (hpos.trans_le (hl t ht)).le,regularGap,
      shifted_read hξ hS hb hf hg.le,shifted_read hξ hS hb hf hg.le]
    exact div_le_div₀ hu (max_le (sub_le_self _ hy) hu) hpos (hl t ht)
  dsimp only
  rw [Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs]
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hi) ha.le).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.div_rpow_of_nonneg _ _ ha.le,
    ENNReal.ofReal_rpow_of_nonneg hpos.le ha.le,div_eq_mul_inv]

end Unified.DotTakeover.Segment
#print axioms Unified.DotTakeover.Segment.bias_left
#print axioms Unified.DotTakeover.Segment.relative_bound
