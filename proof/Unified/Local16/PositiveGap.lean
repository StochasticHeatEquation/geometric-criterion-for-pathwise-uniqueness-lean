import Unified.Local16.DriverArea
import Unified.Local16.MassBias
import Unified.ConvStableLinear

/-! A pointwise nonnegative representative of the ordered mass driver.
Only the joint intensity almost-everywhere order is needed for congruence. -/
open MeasureTheory ProbabilityTheory Set Filter Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ}

def positiveGap (A : Set ℝ) (ξ γ : ℝ) (u v : Paths.Field Ω) (ω : Ω) (s : ℝ≥0) (y : ℝ) :=
  max (regularGap A ξ γ u v ω s y) 0

theorem positive_gap_equation [F.IsComplete P] [F.IsRightContinuous]
    (hA : Bornology.IsBounded A) (hξ : 0 < ξ) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) :
    Compensated D (driver (positiveGap A ξ γ u v)) (gapNoise X Y μ ν) := by
  have hi := gap_equation hA hx hy
  have ha := observed_pred hx.paths.predictable
  have hb := observed_pred hy.paths.predictable
  have hm := measurableSet_le hb.measurable ha.measurable
  have he : ∀ᵐ z ∂P.prod (intensity a), observed v z ≤ observed u z := by
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    filter_upwards [current_order hx.paths hy.paths ho] with ω hw
    apply (Measure.ae_prod_iff_ae_ae (measurable_prodMk_left hm)).mpr
    filter_upwards [nnreal_time (R := fun s => ∀ᵐ y ∂volume, v s ω y ≤ u s ω y) hw] with s hs
    exact Measure.quasiMeasurePreserving_fst.ae (hs.mono fun _ h => NNReal.coe_le_coe.mpr h)
  apply hi.congr_field
  · have eq : driver (positiveGap A ξ γ u v) = fun z => max (gapMark A ξ γ u v z) 0 := by
      funext z
      simp only [driver,positiveGap,max_mul_of_nonneg _ _ (le_max_right _ (0:ℝ)),zero_mul,gapMark]
    rw [eq]
    exact Measurable.max hi.predictable measurable_const
  · filter_upwards [he] with z hz
    have hn : 0 ≤ regularGap A ξ γ u v z.1 z.2.1 z.2.2.1 :=
      (shifted_increment A z.2.2.1 hξ hγ hg hz).1
    simp only [driver,positiveGap,max_eq_left hn,gapMark]

theorem signed_driver_section {H : Ω → ℝ≥0 → ℝ → ℝ}
    (hh : MarkedPredictable F (driver H)) (ω : Ω) :
    Measurable (fun p : Point => H ω p.1 p.2.1 * p.2.2) := by
  have hm : Measurable (fun p : Point => driver H (ω,p.1,p.2.1,1)) :=
    hh.measurable.comp (measurable_const.prodMk
      (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_const)))
  simp only [driver,max_eq_left zero_le_one,mul_one] at hm
  exact hm.mul measurable_snd.snd

end Unified.Local16
