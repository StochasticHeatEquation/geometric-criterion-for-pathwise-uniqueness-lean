import Unified.ShortTransfer.BoxAnalytic
import K3BothTests

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem CriticalGeometry
open Unified Unified.Local16
open SHEClosed.Conditional (Scheme)
open scoped NNReal ENNReal BoundedContinuousFunction
namespace SHEUnified.K3.Physical
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
  {a γ b L ε r k M : ℝ} {d : ClockRoot.Driver P F a} {c : Scheme a} {μ : State}
  {X Y : Paths.Process Ω} {u v : Paths.Field Ω}

def boxEvent (X : Paths.Process Ω) (b k L : ℝ) : Set Ω :=
  {ω | zoomState (X (1-b).toNNReal ω) b k 0 ∈ box L}

def targetEvent (X : Paths.Process Ω) (b k L ε : ℝ) : Set Ω :=
  {ω | zoomState (X (1-b).toNNReal ω) b k 0 ∈ target L ε}

theorem boxEvent_meas (hx : Measurable (X (1-b).toNNReal)) (hb : 0 < b) :
    MeasurableSet (boxEvent X b k L) := by
  have h1 : Continuous (fun ν : State => heatMoment (zoomState ν b k 0) 1) := by
    simp_rw [zoom_moment _ hb zero_lt_one]
    exact continuous_const.mul (heat_cont (by positivity))
  have h2 : Continuous (fun ν : State => heatMoment (zoomState ν b k 0) 128) := by
    simp_rw [zoom_moment _ hb (show (0:ℝ) < 128 by norm_num)]
    exact continuous_const.mul (heat_cont (by positivity))
  exact (measurableSet_le measurable_const (h1.measurable.comp hx)).inter
    (measurableSet_le (h2.measurable.comp hx) measurable_const)

/-- Add the discarded mass back using the actual ordered pair and
its exact heat mean; this is the paper's 6−2=4 bound. -/
theorem pair_box_return (qX : SchemePath d c γ μ X u)
    (qY : SchemePath d c γ (truncateStart μ M) Y v)
    (order : ∀ᵐ ω ∂P, ∀ t, (Y t ω).toMeasure ≤ (X t ω).toMeasure)
    (hb : b ∈ Ioo (0:ℝ) 1) (hε : 0 < ε)
    (cost : b^(-k)*heatMoment (discardedStart μ M) (1+127*b) ≤ 4*ε*b^r)
    (lower : ENNReal.ofReal (6*b^r) ≤ P (targetEvent Y b k L ε)) :
    ENNReal.ofReal (4*b^r) ≤ P (boxEvent X b k L) := by
  let dx := fun ω => heatMoment (zoomState (X (1-b).toNNReal ω) b k 0) 128
  let dy := fun ω => heatMoment (zoomState (Y (1-b).toNNReal ω) b k 0) 128
  let D := fun ω => dx ω - dy ω
  have h128 : (0:ℝ) < 128 := by norm_num
  obtain ⟨ix,ex⟩ := zoom_probe_mean qX hb h128 k
  obtain ⟨iy,ey⟩ := zoom_probe_mean qY hb h128 k
  have id : Integrable D P := ix.sub iy
  have nn : 0 ≤ᵐ[P] D := by
    filter_upwards [order] with ω ho
    exact sub_nonneg.mpr (zoom_probe_order (ho _) hb.1 h128 k)
  have hcost : (∫ ω, D ω ∂P) ≤ 4*ε*b^r := by
    change (∫ ω, dx ω-dy ω ∂P) ≤ _
    rw [integral_sub ix iy,ex,ey,show (128:ℝ)-1=127 by norm_num]
    rw [← truncate_moment μ M (show 0 < 1+127*b by linarith [hb.1]),mul_add,add_sub_cancel_left]
    exact cost
  let bad := {ω | 2*ε ≤ D ω}
  have mark : P.real bad ≤ 2*b^r := by
    have z := (mul_meas_ge_le_integral_of_nonneg nn id (2*ε)).trans hcost
    apply le_of_mul_le_mul_left ?_ (show 0 < 2*ε by positivity)
    convert z using 1 <;> ring
  have subset : targetEvent Y b k L ε ≤ᵐ[P] boxEvent X b k L ∪ bad := by
    filter_upwards [order] with ω ho hlow
    by_cases hb' : ω ∈ bad
    · exact Or.inr hb'
    · left
      have h : D ω < 2*ε := lt_of_not_ge hb'
      have hZ := zoom_probe_order (ho (1-b).toNNReal) hb.1 zero_lt_one k
      have hY : dy ω < L-2*ε := hlow.2
      exact ⟨hlow.1.le.trans hZ,by
        change dx ω ≤ L
        unfold D at h
        linarith⟩
  have hsum := (measure_mono_ae subset).trans (measure_union_le _ _)
  have hsumR := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _,measure_ne_top P _⟩) hsum
  rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at hsumR
  have bp : 0 < b := hb.1
  have loR := ENNReal.toReal_mono (measure_ne_top P _) lower
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 6*b^r)] at loR
  have res : 4*b^r ≤ P.real (boxEvent X b k L) := by
    change P.real (targetEvent Y b k L ε) ≤ P.real (boxEvent X b k L) + P.real bad at hsumR
    change 6*b^r ≤ P.real (targetEvent Y b k L ε) at loR
    linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top P (boxEvent X b k L))]
  exact ENNReal.ofReal_le_ofReal res

#print axioms boxEvent_meas
#print axioms pair_box_return
end SHEUnified.K3.Physical
