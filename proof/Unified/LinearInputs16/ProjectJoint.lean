import Unified.LinearInputs16.MarkEntry
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Measure.SeparableMeasure

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
namespace Unified.LinearInputs16.Project

variable {Z X E : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    {μ : Measure X} [NormedAddCommGroup E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

set_option maxHeartbeats 1200000 in
/-- A measurable parametrization in L² has one jointly measurable
representative, sectionwise ae for EVERY parameter. This is the L²
variant of Unified.Conditional.jointVersion: summable squared error. -/
theorem jointVersion2 {U : Z → Lp E 2 μ} (hu : StronglyMeasurable U) :
    ∃ V : Z × X → E, Measurable V ∧ ∀ z, (fun x => V (z,x)) =ᵐ[μ] U z := by
  classical
  let D (n : ℕ) (z : Z) := dist (hu.approx n z) (U z)
  have close (k : ℕ) (z : Z) : ∃ n, D n z < (1/2 : ℝ)^k :=
    ((Metric.tendsto_nhds.mp (hu.tendsto_approx z)) _ (by positivity)).exists
  let A (k : ℕ) (z : Z) := hu.approx (Nat.find (close k z)) z
  have hm (n : ℕ) : Measurable (fun p : Z × X => hu.approx n p.1 p.2) := by
    borelize ↥(Lp E 2 μ)
    let s := hu.approx n
    let r : Z → s.range := fun z => ⟨s z, s.mem_range_self z⟩
    have hr : Measurable r := s.measurable.subtype_mk
    exact (stronglyMeasurable_uncurry_of_countable (u := fun i : s.range => (i.val : X → E))
      (fun i => Lp.stronglyMeasurable i.val)).measurable.comp
        ((hr.comp measurable_fst).prodMk measurable_snd)
  have hA (k : ℕ) : Measurable (fun p : Z × X => A k p.1 p.2) := by
    apply Measurable.find (p := fun n (p : Z × X) => D n p.1 < (1/2 : ℝ)^k) hm _
      (fun p => close k p.1)
    exact fun n => measurableSet_lt (((hu.approx n).stronglyMeasurable.dist hu).measurable.comp
      measurable_fst) measurable_const
  refine ⟨fun p => limUnder atTop (fun k => A k p.1 p.2),
    (StronglyMeasurable.limUnder (l := atTop) (fun k => (hA k).stronglyMeasurable)).measurable,
    fun z => ?_⟩
  let d := fun k x => edist (A k z x) (U z x) ^ 2
  have hd (k : ℕ) : Measurable (d k) :=
    ((Lp.stronglyMeasurable (A k z)).measurable.edist (Lp.stronglyMeasurable (U z)).measurable).pow_const _
  have fin : (∫⁻ x, ∑' k, d k x ∂μ) ≠ ∞ := by
    rw [lintegral_tsum (fun k => (hd k).aemeasurable)]
    have bound (k : ℕ) : (∫⁻ x, d k x ∂μ) ≤ (1/2 : ℝ≥0∞)^k := by
      have h : dist (A k z) (U z) < (1/2 : ℝ)^k := Nat.find_spec (close k z)
      have h' := ENNReal.ofReal_le_ofReal h.le
      rw [← edist_dist, eDist_eq_eNorm_sub, Lp.eNorm_def, eLpNorm_congr_ae (Lp.coeFn_sub _ _),
        ENNReal.ofReal_pow (by norm_num)] at h'
      have h₂ := pow_le_pow_left₀ zero_le h' 2
      rw [Unified.Theory10.lp_sq ((Lp.stronglyMeasurable _).sub
        (Lp.stronglyMeasurable _)).aestronglyMeasurable] at h₂
      have hq : ENNReal.ofReal (1/2:ℝ)^k ≤ 1 := by
        simpa using (pow_le_pow_left₀ zero_le
          (show ENNReal.ofReal (1/2:ℝ) ≤ 1 by norm_num) k)
      have hb : (ENNReal.ofReal (1/2:ℝ)^k)^2 ≤ ENNReal.ofReal (1/2:ℝ)^k := by
        rw [pow_two]
        exact mul_le_of_le_one_right zero_le hq
      simpa [d, eDist_eq_eNorm_sub, ENNReal.ofReal_div_of_pos] using h₂.trans hb
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (f := fun k => ∫⁻ x, d k x ∂μ)
      (g := fun k => (1/2 : ℝ≥0∞)^k) bound)
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.mpr (by norm_num)
  filter_upwards [ae_lt_top (Measurable.tsum hd) fin] with x hx
  have ht : Tendsto (fun k => A k z x) atTop (𝓝 (U z x)) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne)
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa [Function.comp_def, d, ENNReal.toReal_pow, ← dist_edist, Real.sqrt_sq dist_nonneg] using h.sqrt
  exact ht.limUnder_eq

end Unified.LinearInputs16.Project
#print axioms Unified.LinearInputs16.Project.jointVersion2
