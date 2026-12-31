import Gate13
import Unified.ResolveIdentifyCode
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

open TopologicalSpace Unified.Resolve
theorem measurable_joint (Y : Unified.Paths.Process Ω)
    (my : ∀ t, Measurable (Y t))
    (cy : ∀ o, IsCadlag (fun t => Y t o)) :
    Measurable (fun p : ℝ × Ω => Y p.1.toNNReal p.2) := by
  classical
  let q := denseSeq ℝ≥0
  let f (n i : ℕ) (p : ℝ × Ω) :=
    p.1.toNNReal < q i ∧ q i < p.1.toNNReal + 1/((n:ℝ≥0)+1)
  have he (n : ℕ) (p : ℝ × Ω) : ∃ i, f n i p :=
    (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr (lt_add_of_pos_right _ (by positivity)))
  have hm (n i : ℕ) : MeasurableSet {p | f n i p} :=
    (measurableSet_lt (measurable_real_toNNReal.comp measurable_fst) measurable_const).inter
      (measurableSet_lt measurable_const
        ((measurable_real_toNNReal.comp measurable_fst).add measurable_const))
  have hq (p : ℝ × Ω) : Tendsto (fun n => q (Nat.find (he n p))) atTop (𝓝[>] p.1.toNNReal) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (Nat.find_spec (he n p)).1⟩
    have ht : Tendsto (fun n : ℕ => p.1.toNNReal + 1 / ((n:ℝ≥0)+1)) atTop (𝓝 p.1.toNNReal) := by
      simpa using (tendsto_const_nhds (x:=p.1.toNNReal)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => (Nat.find_spec (he n p)).1.le) (fun n => (Nat.find_spec (he n p)).2.le)
  have hc : Continuous Unified.Resolve.code := by
    apply continuous_pi
    intro i
    have hc : Continuous (fun μ : FiniteMeasure ℝ => Unified.Gaussian.pair μ (probe i)) :=
      FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id (probe i)
    exact (Real.continuous_exp.comp hc.neg).subtype_mk _
  apply measurable_of_code
  have h (n : ℕ) : Measurable (fun p : ℝ × Ω => Unified.Resolve.code (Y (q (Nat.find (he n p))) p.2)) :=
    Measurable.find (f := fun i (p : ℝ × Ω) => Unified.Resolve.code (Y (q i) p.2))
      (fun i => measurable_code.comp ((my _).comp measurable_snd)) (hm n) (he n)
  apply measurable_of_tendsto_metrizable h
  exact tendsto_pi_nhds.mpr fun p =>
    (hc.tendsto _).comp (((cy p.2).isRightContinuous p.1.toNNReal).tendsto.comp (hq p))
