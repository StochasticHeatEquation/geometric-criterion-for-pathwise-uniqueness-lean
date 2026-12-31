import Unified.RenewRegular
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.UniformSpace.Ascoli

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal CompactlySupported
noncomputable section
namespace Unified.Shift
open Unified.Paths

private theorem profile_locally_finite (v : C(ℝ,ℝ≥0)) :
    IsLocallyFiniteMeasure (densityMeasure v) := by
  constructor
  intro x
  let I := Icc (x-1) (x+1)
  have hc : IsCompact I := isCompact_Icc
  obtain ⟨b,hb⟩ := hc.bddAbove_image v.continuous.continuousOn
  refine ⟨I,Icc_mem_nhds (by linarith) (by linarith),?_⟩
  rw [densityMeasure, withDensity_apply _ hc.measurableSet]
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => (b:ℝ≥0∞)) ?_) ?_
  · filter_upwards [ae_restrict_mem hc.measurableSet] with y hy
    exact ENNReal.coe_le_coe.mpr (hb (mem_image_of_mem v hy))
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (by simp) hc.measure_lt_top

private theorem profile_integral {K : Set C(ℝ,ℝ≥0)} (hK : IsCompact K) (f : C_c(ℝ,ℝ)) :
    Continuous (fun v : K => ∫ x, f x ∂densityMeasure v.val) := by
  let B := K ×ˢ tsupport f
  have hc : IsCompact B := hK.prod f.hasCompactSupport.isCompact
  have hev : Continuous (fun p : C(ℝ,ℝ≥0) × ℝ => p.1 p.2) := by fun_prop
  obtain ⟨b,hb⟩ := hc.bddAbove_image hev.continuousOn
  have hf : Continuous f := f.toBoundedContinuousFunction.continuous
  have he (v : K) : (∫ x, f x ∂densityMeasure v.val) = ∫ x, (v.val x : ℝ) * f x :=
    integral_withDensity_eq_integral_smul v.val.continuous.measurable f
  simp_rw [he]
  refine continuous_of_dominated (bound:=fun x => (b:ℝ)*‖f x‖)
    (fun v => ((NNReal.continuous_coe.comp v.val.continuous).mul hf).aestronglyMeasurable)
    (fun v => ae_of_all _ fun x => ?_)
    ((hf.integrable_of_hasCompactSupport f.hasCompactSupport).norm.const_mul _)
    (ae_of_all _ fun x => ?_)
  · by_cases hx : x ∈ tsupport f
    · rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (v.val x).coe_nonneg]
      exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr
        (hb (mem_image_of_mem _ (show (v.val,x) ∈ B from ⟨v.property,hx⟩)))) (norm_nonneg _)
    · have hz : f x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
      simp [hz]
  · exact (NNReal.continuous_coe.comp (hev.comp (continuous_subtypeVal.prodMk continuous_const))).mul
      continuous_const

/-- Weakly closed even when the compact family includes profiles of infinite mass. -/
theorem closed_density_profiles {K : Set C(ℝ,ℝ≥0)} (hK : IsCompact K) :
    IsClosed {μ : FiniteMeasure ℝ | ∃ v ∈ K, (μ : Measure ℝ) = densityMeasure v} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S := {p : FiniteMeasure ℝ × K | (p.1 : Measure ℝ) = densityMeasure p.2.val}
  let B (f : C_c(ℝ,ℝ)) := {p : FiniteMeasure ℝ × K |
    (∫ x, f x ∂(p.1 : Measure ℝ)) = ∫ x, f x ∂densityMeasure p.2.val}
  have hs : S = ⋂ f, B f := by
    ext p
    rw [mem_iInter]
    constructor
    · intro h f
      exact congrArg (fun ν => ∫ x, f x ∂ν) (show (p.1 : Measure ℝ) = densityMeasure p.2.val from h)
    · intro h
      have := profile_locally_finite p.2.val
      exact Measure.ext_of_integral_eq_on_compactlySupported h
  have hc : IsClosed S := by
    rw [hs]
    exact isClosed_iInter fun f => isClosed_eq
      (FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_fst
        f.toBoundedContinuousFunction) ((profile_integral hK f).comp continuous_snd)
  have he : Prod.fst '' S =
      {μ : FiniteMeasure ℝ | ∃ v ∈ K, (μ : Measure ℝ) = densityMeasure v} := by
    ext μ
    constructor
    · rintro ⟨⟨_,v⟩,hv,rfl⟩
      exact ⟨v.val,v.property,hv⟩
    · rintro ⟨v,hv,he⟩
      exact ⟨(μ,⟨v,hv⟩),he,rfl⟩
  rw [← he]
  exact isClosedMap_fst_of_compactSpace S hc

theorem compact_profile_closure {K : Set C(ℝ,ℝ≥0)}
    (he : Equicontinuous (fun v : K => (v.val : ℝ → ℝ≥0)))
    (hb : ∀ x, ∃ b : ℝ≥0, ∀ v ∈ K, v x ≤ b) :
    IsCompact (closure K) := by
  let : T2Space (UniformOnFun ℝ ℝ≥0 {L | IsCompact L}) :=
    UniformOnFun.t2Space_of_covering
      (eq_univ_iff_forall.mpr fun x => mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F:=fun v : C(ℝ,ℝ≥0) => (v : ℝ → ℝ≥0)) (𝔖:={L | IsCompact L}) (fun _ h => h)
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    (fun L _ => he.equicontinuousOn L) ?_
  intro L _ x _
  obtain ⟨b,hb⟩ := hb x
  exact ⟨Icc 0 b,isCompact_Icc,fun v hv => ⟨bot_le,hb v hv⟩⟩

/-- A pointwise bounded, equicontinuous family for each tolerance suffices.
The probabilities can be outer measures and the family need not be closed. -/
theorem grid_of_profiles {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Paths.Process Ω} {τ : Ω → ℝ≥0} {t : ℝ≥0}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set C(ℝ,ℝ≥0),
      Equicontinuous (fun v : K => (v.val : ℝ → ℝ≥0)) ∧
      (∀ x, ∃ b : ℝ≥0, ∀ v ∈ K, v x ≤ b) ∧
      ∀ᶠ n in atTop, P {ω | ¬ ∃ v ∈ K,
        (X (up τ n ω + t) ω : Measure ℝ) = densityMeasure v} ≤ ε) :
    GridContainment P X τ t := by
  intro ε hε
  obtain ⟨K,he,hb,ha⟩ := h ε hε
  refine ⟨_,closed_density_profiles (compact_profile_closure he hb),?_,?_⟩
  · rintro μ ⟨v,_,hv⟩
    exact ⟨v,v.continuous,hv⟩
  · filter_upwards [ha] with n hn
    refine le_trans (measure_mono ?_) hn
    rintro ω hw ⟨v,hv,hμ⟩
    exact hw ⟨v,subset_closure hv,hμ⟩

end Unified.Shift
#print axioms Unified.Shift.closed_density_profiles
#print axioms Unified.Shift.compact_profile_closure
#print axioms Unified.Shift.grid_of_profiles
