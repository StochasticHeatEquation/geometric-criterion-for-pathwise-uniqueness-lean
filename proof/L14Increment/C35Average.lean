import L14Increment.C35Limit
import L14Increment.C35Meas
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Driven SHEClosed.Joint SHEClosed.Conditional
namespace SHEUnified.L14Increment
open Tight Local17.Physical PathSpace L14Amplitude Group12.Increment Marked
set_option synthInstance.maxSize 1200
set_option maxHeartbeats 1200000

namespace TimeRead

variable {i : Option Stable.Index} {γ : ℝ} {ν δ : FiniteMeasure ℝ}
  {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}
  {φ : ℕ → ℕ} {ξ : ℕ → Base i} {z : Full} {T : ℝ≥0}
  {R : Rows i hg ν δ}
variable {a b : ℝ}

theorem refine_limit {x : ℕ → ℝ} {y : ℝ}
    (sub : ∀ d : ℕ → ℕ, StrictMono d →
      ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun n => x (d (s n))) atTop (𝓝 y)) :
    Tendsto x atTop (𝓝 y) := by
  by_contra h
  obtain ⟨V,hV,hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
  obtain ⟨d,hd,miss⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨s,_,lim⟩ := sub d hd
  obtain ⟨n,hn⟩ := (lim.eventually hV).exists
  exact miss (s n) hn

theorem inside (ha : 0 ≤ a) (b : ℝ) :
    (volume : Measure ℝ).restrict (Ioo a b) ≤ times b.toNNReal :=
  Measure.restrict_mono (show Ioo a b ⊆ Ioc 0 (b.toNNReal:ℝ) from fun _ h =>
    ⟨ha.trans_lt h.1,h.2.le.trans (Real.le_coe_toNNReal b)⟩) le_rfl

def finite (R : Rows i hg ν δ) (n : ℕ) (f : Resolve.Probe) (r a b : ℝ) (ω : Base i) :=
  ∫ t in Ioo a b, clip (R.test n f r t.toNNReal ω)

def averaged (i : Option Stable.Index) (γ : ℝ) (f : Resolve.Probe)
    (r a b : ℝ) (z : Full) := ∫ t in Ioo a b, result i γ f r z t

theorem finite_meas (R : Rows i hg ν δ) (n : ℕ) (f : Resolve.Probe) (r a b : ℝ) :
    Measurable (finite R n f r a b) :=
  ((clip_cont.measurable.comp ((joint_test R n f r).comp measurable_swap)).stronglyMeasurable
    |>.integral_prod_right' (ν:=volume.restrict (Ioo a b))).measurable

theorem finite_bound (R : Rows i hg ν δ) (n : ℕ) (f : Resolve.Probe) (r a b : ℝ)
    (ω : Base i) : ‖finite R n f r a b ω‖ ≤ (volume (Ioo a b)).toReal := by
  unfold finite
  simpa only [one_mul, mul_one, Measure.real, Measure.restrict_apply_univ] using
    norm_integral_le_of_norm_le_const (μ:=volume.restrict (Ioo a b))
      (f:=fun t : ℝ => clip (R.test n f r t.toNNReal ω)) (ae_of_all _ (fun _ => clip_norm _))

theorem Good.unclip {n : ℕ} {ω : Base i} (h : Good R n ω) (ha : 0 ≤ a)
    (ht : b.toNNReal ≤ ((n+2:ℕ):ℝ≥0)) (f : Resolve.Probe) (r : ℝ) :
    finite R n f r a b ω = ∫ t in Ioo a b, R.test n f r t.toNNReal ω := by
  apply integral_congr_ae
  filter_upwards [ae_mono (inside ha b) (h.test_range ht f r)] with t h'
  exact clip_id h'

theorem raw_limit (hφ : StrictMono φ) (good : ∀ n, Good R (φ n) (ξ n))
    (lim : Tendsto (fun n => R.rich (φ n) (ξ n)) atTop (𝓝 z))
    (f : Resolve.Probe) (r : ℝ) (ha : 0 ≤ a) (b : ℝ) :
    Tendsto (fun n => ∫ t in Ioo a b, R.test (φ n) f r t.toNNReal (ξ n)) atTop
      (𝓝 (averaged i γ f r a b z)) := by
  apply refine_limit
  intro d hd
  obtain ⟨s,hs,ht,h⟩ := ae_subseq hφ good lim b.toNNReal d hd f r
  refine ⟨s,hs,tendsto_integral_filter_of_norm_le_const
    (.of_forall fun n => ?_) ⟨1,.of_forall fun n => ?_⟩ (ae_mono (inside ha b) h)⟩
  · have m : Measurable (fun t : ℝ => (t,ξ (d (s n)))) :=
      measurable_id.prodMk measurable_const
    exact ((joint_test R _ f r).comp m).aestronglyMeasurable
  · filter_upwards [ae_mono (inside ha b) ((good _).test_range (ht n) f r)] with t h'
    rw [Real.norm_of_nonneg h'.1]
    exact h'.2

theorem finite_limit (hφ : StrictMono φ) (good : ∀ n, Good R (φ n) (ξ n))
    (lim : Tendsto (fun n => R.rich (φ n) (ξ n)) atTop (𝓝 z))
    (f : Resolve.Probe) (r : ℝ) (ha : 0 ≤ a) (b : ℝ) :
    Tendsto (fun n => finite R (φ n) f r a b (ξ n)) atTop
      (𝓝 (averaged i γ f r a b z)) := by
  obtain ⟨N,hN⟩ := exists_nat_ge b.toNNReal
  refine (raw_limit hφ good lim f r ha b).congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have he : N ≤ φ n+2 := hn.trans ((hφ.id_le n).trans (Nat.le_add_right _ _))
  exact ((good n).unclip ha (hN.trans (by exact_mod_cast he)) f r).symm

theorem time_average (hφ : StrictMono φ) (good : ∀ n, Good R (φ n) (ξ n))
    (lim : Tendsto (fun n => R.rich (φ n) (ξ n)) atTop (𝓝 z))
    (f : Resolve.Probe) {r : ℝ} (ha : 0 ≤ a) (_hab : a < b) (_hr : b < r) :
    Tendsto (fun n => (b-a)⁻¹ * finite R (φ n) f r a b (ξ n)) atTop
      (𝓝 ((b-a)⁻¹ * averaged i γ f r a b z)) :=
  (finite_limit hφ good lim f r ha b).const_mul _

end TimeRead
end SHEUnified.L14Increment
