import Unified.Local20.BandInput

/-! Real cutoffs. The two disjoint pieces use the same stable mark measure. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Cap
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

structure Cut where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  lt : lo < hi

def band (k : Cut) : Set Point := {p | p.2.2 ∈ Ioc k.lo k.hi}

theorem band_meas (k : Cut) : MeasurableSet (band k) :=
  measurable_snd.snd measurableSet_Ioc

def mark (k : Cut) (z : ℝ) := (Ioc k.lo k.hi).indicator (fun x => max x 0) z

theorem mark_meas (k : Cut) : Measurable (mark k) :=
  (measurable_id.max measurable_const).indicator measurableSet_Ioc

theorem mark_nonneg (k : Cut) (z : ℝ) : 0 ≤ mark k z :=
  indicator_nonneg (fun _ _ => le_max_right _ _) _

theorem strip_int (a : Index) (k : Cut) :
    IntegrableOn (fun z : ℝ => z) (Ioc k.lo k.hi) (marks a) :=
  (large_first a k.pos).mono_set fun _ h => h.1

theorem mark_int (a : Index) (k : Cut) : Integrable (mark k) (marks a) := by
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  refine (strip_int a k).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  exact (max_eq_left (k.pos.trans hz.1).le).symm

def rate (a : Index) (k : Cut) := ∫ z, mark k z ∂marks a

def tail (a : Index) (M : ℝ) := ∫ z in Ioi M, z ∂marks a

theorem rate_nonneg (a : Index) (k : Cut) : 0 ≤ rate a k :=
  integral_nonneg (mark_nonneg k)

theorem tail_nonneg (a : Index) {M : ℝ} (hm : 0 < M) : 0 ≤ tail a M :=
  setIntegral_nonneg measurableSet_Ioi fun _ hz => (hm.trans hz).le

theorem rate_eq (a : Index) (k : Cut) :
    rate a k = ∫ z in Ioc k.lo k.hi, z ∂marks a := by
  unfold rate mark
  rw [integral_indicator measurableSet_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro z hz
  exact max_eq_left (k.pos.trans hz.1).le

theorem split_tail (a : Index) (k : Cut) :
    rate a k + tail a k.hi = tail a k.lo := by
  rw [rate_eq,tail,tail,← setIntegral_union
    (show Disjoint (Ioc k.lo k.hi) (Ioi k.hi) from disjoint_left.mpr
      fun _ hx hy => (not_lt.mpr hx.2) hy) measurableSet_Ioi
        (strip_int a k) (large_first a (k.pos.trans k.lt))]
  rw [show Ioc k.lo k.hi ∪ Ioi k.hi = Ioi k.lo by
    ext z
    simp only [mem_union,mem_Ioc,mem_Ioi]
    have := k.lt
    grind]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def lift (k : Cut) (f : Plane → E) (p : Point) :=
  if p.1 ∈ Ioc (0:ℝ≥0) 1 then mark k p.2.2 • f (xy p) else 0

theorem lift_meas (k : Cut) {f : Plane → E} (hm : Measurable f) : Measurable (lift k f) :=
  Measurable.ite (measurable_fst measurableSet_Ioc)
    (((mark_meas k).comp measurable_snd.snd).smul (hm.comp xy_meas)) measurable_const

theorem slice_eq (k : Cut) (f : Field) (p : Point) :
    lift k f p = (band k ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) 1).indicator
      (fun q : Point => f (xy q) * max q.2.2 0) p := by
  by_cases ht : p.1 ∈ Ioc (0:ℝ≥0) 1 <;>
    simp [lift,mark,band,ht,indicator,smul_eq_mul,mul_comm]

theorem lift_int (a : Index) (k : Cut) {f : Plane → E} (hm : Measurable f)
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

theorem lift_integral [CompleteSpace E] (a : Index) (k : Cut) {f : Plane → E} (hm : Measurable f)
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


end Unified.Local20.Cap
