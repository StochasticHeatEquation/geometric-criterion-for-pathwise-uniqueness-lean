import Unified.DotTakeover.GroupSegmentResult
import Unified.Local16.RegBoundsActual
import Unified.Local16.LogMean
import Unified.Local16.LogStop
import SheTheorem.EnergyLocalization
import Joint.Moments

/- Direct specialization to the original common-driver regularized pair.
   The only analytic input below, Shift, is the single deterministic
   interval estimate under the actual mass bias. -/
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

def biased (P : Measure Ω) (X Y : Paths.Process Ω) (d : ℝ) :=
  Bias.law P (ratio X Y d) 2

def accrued (Z : Driver P F a) (R : Ω → ℝ≥0 → ℝ → ℝ) (t : ℝ≥0) (w : Ω) : ℝ := by
  cases Z with
  | white W => exact (pathEnergy (fun r w z => R w r z) t w).toReal
  | @marked α D => exact (amplitudeClock α R 0 t w).toReal

theorem accrued_adapted (Z : Driver P F a)
    (hp : PredictableField F (fun r w z => R w r z)) : Adapted F (accrued Z R) := by
  cases Z with
  | white W =>
    intro t
    exact (hp.measurable_pathEnergy t).ennreal_toReal
  | @marked α D =>
    have hm : MarkedPredictable F (driver R) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
      have h : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => R p.1.2 p.1.1 p.2) := hp
      have h' := h.comp (measurable_fst.prodMk (measurable_snd.fst :
        Measurable (fun z : (ℝ≥0 × Ω) × ℝ × ℝ => z.2.1)))
      exact h'.mul (measurable_snd.snd.max measurable_const)
    intro t
    exact ((clock_adapted hm α) t).ennreal_toReal

omit [IsProbabilityMeasure P] in
theorem relative_meas (ha : MeasurableSet S) (had : Adapted F X) (hbd : Adapted F Y)
    (hu : Paths.PredictableField F.predictable u) (hy : Paths.PredictableField F.predictable y) :
    PredictableField F (fun r w z => relative S ξ γ X Y u y w r z) := by
  have hm := Clock.measurable_mass
  have hz : Adapted F (fun t w => massDifference X Y w t) :=
    fun t => (hm.comp (had t)).sub (hm.comp (hbd t))
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h (f : Paths.Field Ω) (hf : Paths.PredictableField F.predictable f) :
      Measurable (fun p : (ℝ≥0 × Ω) × ℝ => shifted S ξ γ p.2 (f p.1.1 p.1.2 p.2)) := by
    have hg : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => f p.1.1 p.1.2 p.2) := hf
    exact (shifted_measurable ha ξ γ).comp
      (measurable_snd.prodMk (NNReal.continuous_coe.measurable.comp hg))
  exact (((h u hu).sub (h y hy)).max measurable_const).div
    ((upperLeft_pred hz).ennreal_toReal.comp measurable_fst)

variable [F.IsComplete P] [F.IsRightContinuous]
    {Z : Driver P F a} {scheme : Scheme a}

theorem path_data (hx : SchemePath Z scheme γ μ X u) : Paths.WeakData P F a μ X u := by
  cases Z with
  | white W =>
    change SHEClosed.Actual.Tight.Series.WhitePath W scheme γ μ X u at hx
    exact hx.data
  | @marked α D =>
    change SHEClosed.Actual.Tight.Series.MarkedPath D scheme γ μ X u at hx
    exact hx.data

theorem bias_martingale (hx : SchemePath Z scheme γ μ X u)
    (hy : SchemePath Z scheme γ ν Y y)
    (d : ℝ) : Martingale (ratio X Y d) F P := by
  have mx := (regularized_bounds hx (le_refl μ.mass)).1.heat.martingale
  have my := (regularized_bounds hy (le_refl ν.mass)).1.heat.martingale
  have eq : ratio X Y d = d⁻¹ • (fun t w => massDifference X Y w t) := by
    funext t w
    simp only [ratio,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  rw [eq]
  exact (mx.sub my).smul _

theorem normalized (hx : SchemePath Z scheme γ μ X u)
    (hy : SchemePath Z scheme γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ) - (ν.mass:ℝ) = d) :
    IsProbabilityMeasure (biased P X Y d) := by
  refine Bias.probability (bias_martingale hx hy d) (ratio_nonneg ho hd) ?_ 2
  filter_upwards [(path_data hx).initial,(path_data hy).initial] with w hw hw'
  rw [ratio,massDifference,hw,hw',he,div_self hd.ne']

/-- All constants are parameters of the deterministic segment estimate.
    This theorem introduces no constant depending on the pair or clock. -/
theorem simultaneous_segment_tail
    (hξ : 0 < ξ) (hS : OrdConnected S)
    (hb : a < 2 → Bornology.IsBounded S) (hf : a = 2 → S = univ)
    (hx : SchemePath Z (.regularized ξ hξ S hS hb hf) γ μ X u)
    (hy : SchemePath Z (.regularized ξ hξ S hS hb hf) γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ) - (ν.mass:ℝ) = d)
    (_hc : 0 < c) (hp : 0 < p) (_hK : 0 < K) (hC : 0 ≤ C)
    (hs : Shift (biased P X Y d) F Y (accrued Z (relative S ξ γ X Y u y))
      (scaling a γ) c p K C)
    (J l : ℕ) (hl : 1 ≤ l) (hj : l ≤ J) :
    Result (biased P X Y d) F Y (accrued Z (relative S ξ γ X Y u y))
      (scaling a γ) c p K C J l := by
  letI : IsProbabilityMeasure (biased P X Y d) := normalized hx hy ho hd he
  have ux := path_data hx
  have uy := path_data hy
  have ha : Adapted F (accrued Z (relative S ξ γ X Y u y)) :=
    accrued_adapted Z (relative_meas hS.measurableSet ux.adapted uy.adapted
      ux.predictable uy.predictable)
  exact transfer uy.adapted uy.cadlag ha hs hp hC hl hj

end Unified.DotTakeover.Segment
#print axioms Unified.DotTakeover.Segment.normalized
#print axioms Unified.DotTakeover.Segment.accrued_adapted
#print axioms Unified.DotTakeover.Segment.simultaneous_segment_tail
