import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace SHEUnified.K3.Entry

/-- A parameter n indexes the simultaneous offset and active-window cutoffs.
A witness w includes the entire regularized solution and its chosen parameters.
The varying-start convergence input is only required along subsequences. -/
theorem uniform_open_entry
    {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [HasOuterApproxClosed Y]
    {K : Set X} (compact : IsSeqCompact K)
    {O : Set Y} (op : IsOpen O)
    (initial : W → X) (law : W → ProbabilityMeasure Y)
    (power : X → ProbabilityMeasure Y) (admissible : ℕ → W → Prop)
    (limit : ∀ (w : ℕ → W), (∀ n, admissible n (w n)) →
      (∀ n, initial (w n) ∈ K) → ∀ x ∈ K, ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (fun n => initial (w (φ n))) atTop (𝓝 x) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto (fun n => law (w (φ (ψ n)))) atTop (𝓝 (power x)))
    {a b : ℝ≥0∞} (gap : a < b)
    (lower : ∀ x ∈ K, b ≤ (power x : Measure Y) O) :
    ∃ n : ℕ, ∀ w, admissible n w → initial w ∈ K → a ≤ (law w : Measure Y) O := by
  by_contra! bad
  choose w hw hk small using bad
  obtain ⟨x,hx,φ,hφ,tφ⟩ := compact (x := fun n => initial (w n)) hk
  obtain ⟨ψ,_,tψ⟩ := limit w hw hk x hx φ hφ tφ
  have port := ProbabilityMeasure.le_liminf_measure_open_of_tendsto tψ op
  exact gap.not_ge ((lower x hx).trans (port.trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun n => (small (φ (ψ n))).le))))

theorem entry_gap {b : ℝ} (hb : 0 < b) (r : ℝ) :
    ENNReal.ofReal (6 * b ^ r) < ENNReal.ofReal (8 * b ^ r) := by
  have hr := Real.rpow_pos_of_pos hb r
  exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (show (0:ℝ) < 8 by norm_num) hr)).mpr
    (mul_lt_mul_of_pos_right (by norm_num) hr)

/-- The regularization-limit interface uses weak convergence of the starts,
vanishing offsets and eventual containment of every bounded interval. -/
theorem compact_regularized_entry_of_limit
    {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [HasOuterApproxClosed Y]
    {K : Set X} (compact : IsSeqCompact K)
    {O : Set Y} (op : IsOpen O)
    (initial : W → X) (law : W → ProbabilityMeasure Y)
    (power : X → ProbabilityMeasure Y)
    (offset : W → ℝ) (active : W → Set ℝ)
    (limit : ∀ w : ℕ → W, (∀ n, initial (w n) ∈ K) →
      (∀ n, 0 < offset (w n)) → Tendsto (offset ∘ w) atTop (𝓝 0) →
      (∀ a d : ℝ, ∀ᶠ n in atTop, Icc a d ⊆ active (w n)) →
      ∀ x ∈ K, Tendsto (initial ∘ w) atTop (𝓝 x) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (law ∘ w ∘ ψ) atTop (𝓝 (power x)))
    {b : ℝ} (hb : 0 < b) (r : ℝ)
    (lower : ∀ x ∈ K, ENNReal.ofReal (8 * b ^ r) ≤ (power x : Measure Y) O) :
    ∃ ε > (0:ℝ), ∃ R > (0:ℝ), ∀ w, offset w ∈ Ioc 0 ε →
      Icc (-R) R ⊆ active w → initial w ∈ K →
      ENNReal.ofReal (6 * b ^ r) ≤ (law w : Measure Y) O := by
  let rad : ℕ → ℝ := fun n => n + (1:ℝ)
  have rp (n : ℕ) : 0 < rad n := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have tr : Tendsto rad atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) ≤ rad n from le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  let ok : ℕ → W → Prop := fun n w =>
    offset w ∈ Ioc 0 (rad n)⁻¹ ∧ Icc (-rad n) (rad n) ⊆ active w
  have step : ∀ (w : ℕ → W), (∀ n, ok n (w n)) →
      (∀ n, initial (w n) ∈ K) → ∀ x ∈ K, ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (fun n => initial (w (φ n))) atTop (𝓝 x) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto (fun n => law (w (φ (ψ n)))) atTop (𝓝 (power x)) := by
    intro w hw hk x hx φ hφ tx
    have t := tr.comp hφ.tendsto_atTop
    refine limit (w ∘ φ) (fun n => hk _) (fun n => (hw (φ n)).1.1) ?_ ?_ x hx tx
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_inv_atTop_zero.comp t) (fun n => (hw (φ n)).1.1.le)
        (fun n => (hw (φ n)).1.2)
    · intro a d
      filter_upwards [t.eventually (eventually_ge_atTop (-a)),t.eventually (eventually_ge_atTop d)]
        with n ha hd
      exact (Icc_subset_Icc (neg_le.mp ha) hd).trans (hw (φ n)).2
  obtain ⟨n,hn⟩ := uniform_open_entry compact op initial law power ok step (entry_gap hb r) lower
  exact ⟨_,inv_pos.mpr (rp n),_,rp n,fun w ho hw => hn w ⟨ho,hw⟩⟩

#check compact_regularized_entry_of_limit
#print axioms compact_regularized_entry_of_limit
#check uniform_open_entry
#print axioms uniform_open_entry
#print axioms entry_gap
end SHEUnified.K3.Entry
