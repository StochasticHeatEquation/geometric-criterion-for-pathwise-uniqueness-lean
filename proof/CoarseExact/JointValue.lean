import DotL11PhysicalTilt
import G23Kernel
import Mathlib.Probability.Kernel.MeasurableIntegral

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
set_option maxHeartbeats 1800000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
local instance : PseudoMetrizableSpace (FiniteMeasure ℝ) :=
  SHEUnified.R2B.read_inducing.pseudoMetrizableSpace

/-- Joint measurability of a measurable test read against the actual finite
measure, with no deterministic density assumption at that time. -/
theorem joint_finite_integral {ι : Type*} [MeasurableSpace ι] {f : ι × ℝ → ℝ}
    {U : ι → FiniteMeasure ℝ} (hU : Measurable U) (hf : Measurable f) :
    Measurable fun i => ∫ z, f (i,z) ∂(U i : Measure ℝ) := by
  classical
  have hm : Measurable (fun i => (U i : Measure ℝ)) := measurable_subtypeVal.comp hU
  let Q : ℕ → Kernel ι ℝ := fun n =>
    ⟨fun i => if (U i : Measure ℝ) univ ≤ n then (U i : Measure ℝ) else 0,
      Measurable.ite (measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp hm)
        measurable_const) hm measurable_const⟩
  have (n : ℕ) : IsFiniteKernel (Q n) := by
    refine ⟨n,ENNReal.natCast_lt_top _,fun i => ?_⟩
    change (if (U i : Measure ℝ) univ ≤ n then (U i : Measure ℝ) else 0) univ ≤ n
    split <;> simp_all only [FunLike.coe_zero,Pi.zero_apply,zero_le]
  refine measurable_of_tendsto_metrizable (fun n =>
    (hf.stronglyMeasurable.integral_kernel_prod_right' (κ:=Q n)).measurable)
    (tendsto_pi_nhds.mpr (fun i => ?_))
  obtain ⟨N,hN⟩ := ENNReal.exists_nat_gt (measure_ne_top (U i : Measure ℝ) univ)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  have hq : Q n i = U i := ite_eq_left (hN.le.trans (Nat.cast_le.mpr hn))
  simp [hq]

theorem joint_payoff (K e R : ℝ) :
    Measurable (fun z : ℝ × State => payoff (V K e R z.1) z.2) := by
  have hf : Measurable (fun p : (ℝ × State) × ℝ => V K e R p.1.1 p.2) := by
    unfold V square
    fun_prop
  exact (joint_finite_integral (U:=Prod.snd) measurable_snd hf).neg.exp

/-- Generic finite-measure version of the already accepted right-grid
joint measurability argument. -/
theorem joint_right_state {Ω : Type*} [MeasurableSpace Ω] {I : ℝ≥0 → Ω → State}
    (hm : ∀ t, Measurable (I t)) (hc : ∀ ω, IsRightContinuous (fun t => I t ω)) :
    Measurable (Function.uncurry I) := by
  classical
  let p (k n : ℕ) (z : ℝ≥0 × Ω) :=
    denseSeq ℝ≥0 n ∈ Ioo z.1 (z.1 + 1 / ((k:ℝ≥0)+1))
  have hex (k : ℕ) (z : ℝ≥0 × Ω) : ∃ n, p k n z :=
    (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr (lt_add_of_pos_right _ (by positivity)))
  let q (k : ℕ) (z : ℝ≥0 × Ω) := denseSeq ℝ≥0 (Nat.find (hex k z))
  have hq (k : ℕ) (z : ℝ≥0 × Ω) :
      q k z ∈ Ioo z.1 (z.1 + 1 / ((k:ℝ≥0)+1)) := Nat.find_spec (hex k z)
  have hm' (k : ℕ) : Measurable (fun z : ℝ≥0 × Ω => I (q k z) z.2) := by
    apply Measurable.find (f := fun n z => I (denseSeq ℝ≥0 n) z.2)
      (p := p k) (fun n => (hm (denseSeq ℝ≥0 n)).comp (f := Prod.snd) measurable_snd) _ (hex k)
    intro n
    exact (measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const (measurable_fst.add measurable_const))
  apply measurable_of_tendsto_metrizable hm'
  apply tendsto_pi_nhds.mpr
  intro z
  have ht : Tendsto (fun k => q k z) atTop (𝓝 z.1) := by
    have hl : Tendsto (fun k : ℕ => z.1 + 1/((k:ℝ≥0)+1)) atTop (𝓝 z.1) := by
      simpa using (tendsto_const_nhds (x := z.1)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun k => (hq k z).1.le) (fun k => (hq k z).2.le)
  exact (hc z.2 z.1).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall fun k => (hq k z).1⟩)

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.joint_finite_integral
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.joint_payoff
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.joint_right_state
