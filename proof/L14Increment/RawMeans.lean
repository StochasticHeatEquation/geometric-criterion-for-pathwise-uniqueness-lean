import L14Increment.JointVersion
import L14Increment.AveragePass
import L14Increment.WeightPast
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}

set_option synthInstance.maxSize 1200

open Marked
namespace Passage

variable {φ : ℕ → ℕ} {Z : Ω → Full} {R : Rows i hg ν δ}
    {f : Resolve.Probe} {V W : ℝ → Ω → ℝ}

theorem Averaged.congr (av : Averaged R φ Z P f r V)
    (e : ∀ᵐ ω ∂P, ∀ t, W t ω = V t ω) : Averaged R φ Z P f r W := by
  intro a b ha hab hbr
  obtain ⟨G,hg,h⟩ := av a b ha hab hbr
  refine ⟨G,hg,?_⟩
  filter_upwards [h,e] with ω hw he
  have eq : mean W a b ω = mean V a b ω := by
    unfold mean
    simp_rw [he]
  rw [eq]
  exact hw

theorem raw_means (hz : Measurable Z) (hφ : StrictMono φ)
    (lim : TendstoInDistribution (fun n => R.rich (φ n)) atTop Z (fun _ => law i) P)
    {V : ℝ≥0 → Ω → ℝ} (hm : ∀ t, Measurable (V t))
    (h01 : ∀ t ω, V t ω ∈ Icc (0:ℝ) 1)
    (hc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => V t ω))
    (av : Averaged R φ Z P f r (fun t => V t.toNNReal)) :
    IntervalPast.RawMeans P (history (source i) hz) V r := by
  obtain ⟨W,hw,_,e⟩ := joint_version hm h01 hc
  intro s _ A ha a b c d hsa hab hbr hsc hcd hdr
  have he : IntervalPast.reading P V A = (fun t => ∫ ω in A, W t ω ∂P) := by
    funext t
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae e] with ω h
    exact (h t).symm
  rw [IntervalPast.mean,IntervalPast.mean,he,← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo]
  exact average_pass R hz hφ lim hw (av.congr e) ha hsa hab hbr hsc hcd hdr

end Passage

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Passage.Averaged.congr
#print axioms SHEUnified.L14Increment.Passage.raw_means
