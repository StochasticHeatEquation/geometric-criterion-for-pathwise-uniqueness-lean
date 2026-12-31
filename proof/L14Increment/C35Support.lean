import L14Increment.C35Lines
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
open Tight.Series

def tops (R : Rows i hg ν δ) (n : ℕ) (ω : Base i) := Limit.slices (R.top n) ω
def lows (R : Rows i hg ν δ) (n : ℕ) (ω : Base i) := Limit.slices (R.low n) ω

structure Good (R : Rows i hg ν δ) (n : ℕ) (ω : Base i) : Prop where
  hi : Valid (tops R n ω)
  lo : Valid (lows R n ω)
  ord : ∀ t : ℝ≥0, 0 < t → t ≤ ((n+2:ℕ):ℝ≥0) → ∀ y, R.low n t ω y ≤ R.top n t ω y

theorem good_ae (R : Rows i hg ν δ) (n : ℕ) : ∀ᵐ ω ∂law i, Good R n ω := by
  let b := recipe (row i n).layer (.power (α:=orderedAlpha i)) (by omega) (in_range i hg)
  have hd : 0 < 1/((n+2:ℕ):ℝ) := by positivity
  filter_upwards [(R n).property.2.1,
    generated_valid (madeDriver (source i)) (row i n).layer b ν hd,
    generated_valid (R.upperDriver n) (row i n).layer b (ν+δ) hd] with ω ho hu hx
  exact ⟨hx,hu,ho⟩

variable {n : ℕ} {ω : Base i}

theorem Good.order (h : Good R n ω) (ht : T ≤ ((n+2:ℕ):ℝ≥0)) :
    ∀ᵐ p ∂slab T, slice (R.low n) ω p ≤ slice (R.top n) ω p := by
  unfold slab
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
    with p hp
  exact h.ord p.1 hp.1 (hp.2.trans ht) p.2

theorem Good.test_range (h : Good R n ω) (ht : T ≤ ((n+2:ℕ):ℝ≥0))
    (f : Resolve.Probe) (r : ℝ) :
    ∀ᵐ t ∂times T, R.test n f r t.toNNReal ω ∈ Icc (0:ℝ) 1 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc, line_int h.hi T,line_int h.lo T]
    with t he hx hu
  have ht0 := Real.toNNReal_pos.mpr he.1
  have hle : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr he.2
  have l : head ν (n+2) (R.low n) f r t.toNNReal ω ≤
      head (ν+δ) (n+2) (R.top n) f r t.toNNReal ω := by
    simp only [head,ite_eq_right ht0.ne']
    exact integral_mono (probe_int hu (f.flow _).f) (probe_int hx (f.flow _).f)
      (fun y => mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.mpr (h.ord _ ht0 (hle.trans ht) y)) ((f.flow _).pos y))
  unfold Rows.test trial
  exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
    (sub_nonpos.mpr ((neg_nonpos.mpr (sub_nonneg.mpr l)).trans
      (integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ => Band.psi_pos _)))⟩

theorem strong_pair (good : ∀ n, Good R (φ n) (ξ n))
    (lim : Tendsto (fun n => R.rich (φ n) (ξ n)) atTop (𝓝 z)) :
    Strong (fun n => tops R (φ n) (ξ n)) (line z.1.1.1) ∧
    Strong (fun n => lows R (φ n) (ξ n)) (line z.1.2.1) := by
  constructor
  · refine ⟨fun n => (good n).hi,line_valid _,?_⟩
    rw [line_encode]
    exact (continuous_fst.fst.fst.tendsto z).comp lim
  · refine ⟨fun n => (good n).lo,line_valid _,?_⟩
    rw [line_encode]
    exact (continuous_fst.snd.fst.tendsto z).comp lim

end TimeRead
end SHEUnified.L14Increment
