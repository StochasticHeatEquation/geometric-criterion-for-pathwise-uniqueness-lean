import L44.Rows

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} {q r : Ω × ℝ≥0 × ℝ → ℝ}

variable {d : ℝ}

def rowLimit (d : ℝ) (T : ℝ≥0) := (1 - Real.exp (-d * T)) / d

theorem rowLimit_lt (hd : 0 < d) (T : ℝ≥0) : d * rowLimit d T < 1 := by
  rw [rowLimit,mul_div_cancel₀ _ hd.ne']
  exact sub_lt_self _ (Real.exp_pos _)

def elapsed (d : ℝ) (s t : ℝ≥0) := if s < t then Real.exp (-d * ((t:ℝ) - s)) else 0

def ticks (T : ℝ≥0) := ((volume : Measure ℝ).comap NNReal.toReal).restrict (Ioc 0 T)

theorem ticks_map (T : ℝ≥0) : (ticks T).map NNReal.toReal = volume.restrict (Ioc (0:ℝ) (T:ℝ)) := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hp : NNReal.toReal ⁻¹' Ioc (0:ℝ) (T:ℝ) = Ioc 0 T := by ext t; simp
  rw [ticks,← hp,← Measure.restrict_map he.measurable measurableSet_Ioc,
    he.map_comap,NNReal.range_coe,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (show Ioc (0:ℝ) (T:ℝ) ⊆ Ici 0 from fun _ hx => hx.1.le)]

theorem elapsed_mem (hd : 0 < d) (s T : ℝ≥0) : Integrable (elapsed d s) (ticks T) := by
  have hm : Measurable (elapsed d s) := by
    unfold elapsed
    apply Measurable.ite (measurableSet_lt measurable_const measurable_id) _ measurable_const
    fun_prop
  have hfin : IsFiniteMeasure (ticks T) := by
    constructor
    have h := congrArg (fun μ : Measure ℝ => μ univ) (ticks_map T)
    simp only [Measure.map_apply NNReal.continuous_coe.measurable MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply_univ] at h
    rw [h,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with t
  unfold elapsed
  split
  next h =>
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le)
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h.le))
  simp

theorem exp_primitive (hd : 0 < d) {s t : ℝ} (hst : s ≤ t) :
    (∫ u in Ioc s t, Real.exp (-d * (u - s))) = (1 - Real.exp (-d * (t - s))) / d := by
  let F : ℝ → ℝ := fun x => (1 - Real.exp (-d * (x - s))) / d
  have hF (x : ℝ) : HasDerivAt F (Real.exp (-d * (x - s))) x := by
    have h := (((((hasDerivAt_id' x).sub_const s).const_mul (-d)).exp).const_sub 1).div_const d
    convert h using 1
    field_simp
  rw [← intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => hF x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [F]

theorem elapsed_bound (hd : 0 < d) (s T : ℝ≥0) :
    (∫ t, elapsed d s t ∂ticks T) ≤ rowLimit d T := by
  let g := (Ioi (s:ℝ)).indicator (fun x : ℝ => Real.exp (-d * (x - s)))
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have e : elapsed d s = fun t : ℝ≥0 => g (t:ℝ) := by
    funext t
    by_cases h : s < t
    · rw [elapsed,ite_eq_left h]
      unfold g
      rw [indicator_of_mem (show (t:ℝ) ∈ Ioi (s:ℝ) from NNReal.coe_lt_coe.mpr h)]
    rw [elapsed,ite_eq_right h]
    unfold g
    rw [indicator_of_notMem (show (t:ℝ) ∉ Ioi (s:ℝ) from mt NNReal.coe_lt_coe.mp h)]
  rw [e,← he.integral_map g,ticks_map]
  have hint : Ioc (0:ℝ) (T:ℝ) ∩ Ioi (s:ℝ) = Ioc (s:ℝ) (T:ℝ) := by
    ext t
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨s.coe_nonneg.trans_lt h.1,h.2⟩,h.1⟩⟩
  unfold g
  rw [setIntegral_indicator measurableSet_Ioi,hint]
  rcases le_total (s:ℝ) T with h|h
  · rw [exp_primitive hd h,rowLimit]
    exact div_le_div_of_nonneg_right (sub_le_sub_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (sub_le_self _ s.coe_nonneg) (neg_nonpos.mpr hd.le))) _) hd.le
  rw [Ioc_eq_empty_of_le h,setIntegral_empty,rowLimit]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) T.coe_nonneg))) hd.le

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.rowLimit_lt
#print axioms Unified.DotTakeover.L44.elapsed_mem
#print axioms Unified.DotTakeover.L44.elapsed_bound
