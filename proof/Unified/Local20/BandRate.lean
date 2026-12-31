import Unified.Local20.BandWitness
import Unified.PoissonUnit
import Unified.BridgeVariation

/-! The actual first moment of the mark band and its action on
integrable deterministic vector fields on the slab. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Band
open Unified.Stable
open scoped Unified.Conv
abbrev Plane := ℝ × ℝ

def mark (k : ℕ) (z : ℝ) :=
  (Icc (1/((k:ℝ)+1)) ((k:ℝ)+1)).indicator (fun x => max x 0) z

theorem mark_meas (k : ℕ) : Measurable (mark k) :=
  (measurable_id.max measurable_const).indicator measurableSet_Icc

theorem mark_nonneg (k : ℕ) (z : ℝ) : 0 ≤ mark k z :=
  indicator_nonneg (fun _ _ => le_max_right _ _) _

theorem mark_int (a : Index) (k : ℕ) : Integrable (mark k) (marks a) := by
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  have h : 0 < 1 / ((k:ℝ)+1) := by positivity
  have hs : Icc (1 / ((k:ℝ)+1)) ((k:ℝ)+1) ⊆ Ioi (1 / ((k:ℝ)+1) / 2) :=
    fun _ hz => (half_lt_self h).trans_le hz.1
  refine ((large_first a (half_pos h)).mono_set hs).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  exact (max_eq_left (h.le.trans hz.1)).symm

def rate (a : Index) (k : ℕ) := ∫ z, mark k z ∂marks a

theorem rate_nonneg (a : Index) (k : ℕ) : 0 ≤ rate a k :=
  integral_nonneg (mark_nonneg k)

def xy (p : Point) : Plane := (p.1,p.2.1)
theorem xy_meas : Measurable xy :=
  (measurable_coe_nnreal_real.comp measurable_fst).prodMk measurable_snd.fst

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def lift (k : ℕ) (f : Plane → E) (p : Point) :=
  if p.1 ∈ Ioc (0:ℝ≥0) 1 then mark k p.2.2 • f (xy p) else 0

theorem lift_meas (k : ℕ) {f : Plane → E} (hm : Measurable f) : Measurable (lift k f) :=
  Measurable.ite (measurable_fst measurableSet_Ioc)
    (((mark_meas k).comp measurable_snd.snd).smul (hm.comp xy_meas)) measurable_const

theorem slice_eq (k : ℕ) (f : Field) (p : Point) :
    lift k f p = (band k ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) 1).indicator
      (fun q : Point => f (xy q) * max q.2.2 0) p := by
  by_cases ht : p.1 ∈ Ioc (0:ℝ≥0) 1 <;>
    simp [lift,mark,band,ht,indicator,smul_eq_mul,mul_comm]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem time_integral (g : ℝ → E) :
    (∫ s in Ioc (0:ℝ) 1, g s) =
      ∫ s in Ioc (0:ℝ≥0) 1, g (s:ℝ) ∂((volume : Measure ℝ).comap NNReal.toReal) := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hpre : NNReal.toReal ⁻¹' Ioc (0:ℝ) 1 = Ioc 0 1 := by ext s; simp
  rw [← he.integral_map g, ← hpre, ← Measure.restrict_map he.measurable measurableSet_Ioc,
    he.map_comap, NNReal.range_coe, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (show Ioc (0:ℝ) 1 ⊆ Ici 0 from fun _ hx => hx.1.le)]

theorem lift_int (a : Index) (k : ℕ) {f : Plane → E} (hm : Measurable f)
    (hi : Integrable f slab) : Integrable (lift k f) (intensity a) := by
  refine ⟨(lift_meas k hm).aestronglyMeasurable, ?_⟩
  have hh := hi.hasFiniteIntegral
  rw [HasFiniteIntegral,slab_eq,lintegral_prod _ hm.eNorm.aemeasurable] at hh
  rw [HasFiniteIntegral,intensity,lintegral_prod _ (lift_meas k hm).eNorm.aemeasurable]
  refine lt_of_eq_of_lt ?_ (ENNReal.mul_lt_top hh (mark_int a k).hasFiniteIntegral)
  rw [← lintegral_mul_const' _ _ (mark_int a k).hasFiniteIntegral.ne,← NNReal.coe_one,
    Clock.time_comap,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro s
  by_cases hs : s ∈ Ioc (0:ℝ≥0) 1
  · rw [indicator_of_mem hs,lintegral_prod (fun y : ℝ × ℝ => ‖lift k f (s,y)‖ₑ)
      (((lift_meas k hm).comp (measurable_const (a := s) |>.prodMk measurable_id)).eNorm.aemeasurable),
      ← lintegral_mul_const' _ _ (mark_int a k).hasFiniteIntegral.ne]
    apply lintegral_congr
    intro y
    rw [← lintegral_const_mul _ (mark_meas k).eNorm]
    apply lintegral_congr
    intro z
    simp only [lift,hs,ite_true,xy,← ofReal_norm,norm_smul,ENNReal.ofReal_mul (norm_nonneg _)]
    exact mul_comm _ _
  · simp [lift,hs]

theorem lift_integral [CompleteSpace E] (a : Index) (k : ℕ) {f : Plane → E} (hm : Measurable f)
    (hi : Integrable f slab) :
    (∫ p, lift k f p ∂intensity a) = rate a k • ∫ q, f q ∂slab := by
  have ht := lift_int a k hm hi
  rw [intensity] at ht
  rw [slab_eq] at hi
  rw [intensity,integral_prod _ ht,slab_eq,integral_prod _ hi,time_integral,
    ← integral_smul,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [ht.prod_right_ae] with s hs
  by_cases h : s ∈ Ioc (0:ℝ≥0) 1
  · rw [indicator_of_mem h,integral_prod _ hs,← integral_smul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [lift,h,ite_true,xy,integral_smul_const,rate]
  · simp [lift,h]

end Unified.Local20.Band

#check Unified.Local20.Band.lift_integral
#print axioms Unified.Local20.Band.mark_int
#print axioms Unified.Local20.Band.lift_int
#print axioms Unified.Local20.Band.lift_integral
