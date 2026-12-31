import L14Increment.ReadLaw
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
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

set_option synthInstance.maxSize 640
open Marked
namespace Marked

omit [IsProbabilityMeasure P] in
theorem joint_ae {f : ℕ → Ω → Limit.ArrayR} {g : Ω → Limit.ArrayR}
    (h : ∀ q : ℕ, TendstoInMeasure P (fun n ω => f n ω q) atTop (fun ω => g ω q)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => f (ψ n) ω) atTop (𝓝 (g ω)) := by
  let r := fun n : ℕ => (2 : ℝ≥0∞)⁻¹ ^ n
  have hr (n : ℕ) : 0 < r n := by
    unfold r
    exact pos_iff_ne_zero.mpr (pow_ne_zero n (by norm_num))
  have good (n : ℕ) : ∀ᶠ k in atTop, ∀ q ∈ Iic n,
      P {ω | r n ≤ edist (f k ω q) (g ω q)} ≤ r n := by
    apply (eventually_all_finite (finite_Iic n)).mpr
    exact fun q _ => ((h q (r n) (hr n)).eventually (gt_mem_nhds (hr n))).mono fun _ h => h.le
  obtain ⟨ψ,hψ,hb⟩ := extraction_forall_of_eventually good
  refine ⟨ψ,hψ,?_⟩
  simp only [tendsto_pi_nhds]
  apply ae_all_iff.mpr
  intro q
  let B := fun n => {ω | q ≤ n ∧ r n ≤ edist (f (ψ n) ω q) (g ω q)}
  have bd (n : ℕ) : P (B n) ≤ r n := by
    by_cases hq : q ≤ n
    · exact (measure_mono fun ω (e : ω ∈ B n) => e.2).trans (hb n q hq)
    simp [B,hq]
  have fin : ∑' n, P (B n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum bd)
    simp only [r,ENNReal.tsum_geometric,ENNReal.one_sub_inv_two,inv_inv]
    norm_num
  filter_upwards [ae_eventually_notMem fin] with ω ho
  refine EMetric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := ENNReal.exists_inv_two_pow_lt hε.ne'
  filter_upwards [ho,eventually_ge_atTop N,eventually_ge_atTop q] with n hn hNn hqn
  have e : edist (f (ψ n) ω q) (g ω q) < r n := lt_of_not_ge fun h => hn ⟨hqn,h⟩
  exact e.trans_le ((pow_le_pow_of_le_one zero_le (by norm_num : (2 : ℝ≥0∞)⁻¹ ≤ 1) hNn).trans hN.le)

end Marked

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Marked.joint_ae
