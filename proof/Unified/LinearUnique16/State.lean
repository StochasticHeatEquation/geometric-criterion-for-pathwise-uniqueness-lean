import Unified.LinearUnique16.Scalar
import Unified.LinearInputs16.KilledRows
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16.Unique
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T t : ℝ≥0} {D : Set ℝ} {b c u v : ScalarField Ω} {L C M : ℝ} {A : Heat}
    {σ : Ω → ℝ≥0} {μ : Start Ω} {R R' : Source Ω} {f : ℝ → ℝ}

/-- Pointwise deterministic rows, necessary at atoms of the source. -/
def KernelDom (Q : Rows A) : Prop :=
  ∀ t s : ℝ≥0, s < t → ∀ y z : ℝ, ‖Q.kernel (t,y) (s,z)‖ ≤ heatKernel ((t:ℝ)-s) (y-z)

lemma line_dom : KernelDom freeRows := by
  intro t s h y z
  change ‖heatKernel ((t:ℝ)-s) (y-z)‖ ≤ _
  exact (Real.norm_of_nonneg (heatKernel_nonneg _ _)).le

lemma killed_dom {E : Type*} [MeasurableSpace E] (V : KilledDensity E)
    (k : Plane → ℝ → ℝ) (hm : Measurable (Function.uncurry k))
    (he : ∀ t x p, V.k t (0,x) p = if (0:ℝ) < p.1 ∧ p.1 < (t:ℝ)
        then k (p.1,x) p.2 else 0)
    (hp : ∀ p z, 0 ≤ k p z) (hk : ∀ p z, k p z ≤ heatKernel p.1 (p.2-z)) :
    KernelDom (killedRows V k hm he) := by
  intro t s hs y z
  change ‖if (s:ℝ) < t then k ((t:ℝ)-s,y) z else 0‖ ≤ _
  rw [ite_eq_left (NNReal.coe_lt_coe.mpr hs),Real.norm_of_nonneg (hp _ _)]
  exact hk _ _

def propTest (D : Set ℝ) (Q : Rows A) (f : ℝ → ℝ) (t s : ℝ≥0) (y : ℝ) :=
  if s = t then f y else if s < t then ∫ z in D, Q.kernel (t,y) (s,z) * f z else 0

lemma test_meas (Q : Rows A) (hf : Measurable f) (t : ℝ≥0) (D : Set ℝ) :
    Measurable (Function.uncurry (propTest D Q f t)) := by
  have h : Measurable (fun p : (ℝ≥0 × ℝ) × ℝ =>
      Q.kernel (t,p.1.2) (p.1.1,p.2) * f p.2) :=
    (Q.meas.comp ((measurable_const.prodMk measurable_fst.snd).prodMk
      ((NNReal.continuous_coe.measurable.comp measurable_fst.fst).prodMk measurable_snd))).mul
        (hf.comp measurable_snd)
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (hf.comp measurable_snd) (Measurable.ite (measurableSet_lt measurable_fst measurable_const)
      (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict D)).measurable measurable_const)

lemma test_bound {Q : Rows A} (hd : KernelDom Q) (hD : MeasurableSet D)
    (hm : ∀ y, ‖f y‖ ≤ M) (t s : ℝ≥0) (y : ℝ) : ‖propTest D Q f t s y‖ ≤ M := by
  have hm' := (norm_nonneg _).trans (hm y)
  unfold propTest
  split
  · exact hm y
  split
  · rename_i hs
    have h : 0 < (t:ℝ)-s := sub_pos.mpr (NNReal.coe_lt_coe.mpr hs)
    rw [← integral_indicator hD]
    refine (norm_integral_le_of_norm_le ((integrable_heatKernel_sub h y).mul_const M)
      (ae_of_all _ fun z => ?_)).trans_eq ?_
    · by_cases hz : z ∈ D
      · rw [indicator_of_mem hz,norm_mul]
        exact mul_le_mul (hd t s hs y z) (hm z) (norm_nonneg _) (heatKernel_nonneg _ _)
      rw [indicator_of_notMem hz,norm_zero]
      exact mul_nonneg (heatKernel_nonneg _ _) hm'
    · rw [integral_mul_const,integral_heatKernel_sub h y,one_mul]
  · simpa using hm'

def testField (D : Set ℝ) (Q : Rows A) (f : ℝ → ℝ) (t : ℝ≥0) (b u : ScalarField Ω) :
    ScalarField Ω :=
  fun s ω y => propTest D Q f t s y * (b s ω y * u s ω y)

lemma test_input {Q : Rows A} (hd : KernelDom Q) (hD : MeasurableSet D)
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) (t : ℝ≥0)
    (hb : Multiplier F D b L) (hu : FieldL2 P F T u) :
    FieldL2 P F T (testField D Q f t b u) := by
  have hp : PredictableField F (testField D Q f t b u) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => p.1.1) :=
      (Picard.predictable_time (F:=F)).comp measurable_fst
    exact ((test_meas Q hf t D).comp (ht.prodMk measurable_snd)).mul (hb.pred.mul hu.pred)
  refine ⟨hp,?_⟩
  filter_upwards [hu.mem] with ω hw
  refine hw.of_le_mul (c:=M*L) (slice_meas (show Tail.Pred F _ from hp) ω).aestronglyMeasurable ?_
  filter_upwards with p
  simp only [slice,testField,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (test_bound hd hD hm t _ _)
    (hb.bound _ _ _) (norm_nonneg _) ((norm_nonneg _).trans (hm 0))) (norm_nonneg _)

def state (B : Integral P F T) (D : Set ℝ) (Q : Rows A) (μ : Start Ω) (R : Source Ω)
    (b c u : ScalarField Ω) (f : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (∫ y in D, propTest D Q f t 0 y ∂(μ ω).toMeasure) +
  (∫ q in Iic t ×ˢ D, propTest D Q f t q.1 q.2 ∂(R ω).toMeasure) +
  B.scalar (testField D Q f t b u) t ω +
  ∫ p, slice (testField D Q f t c u) ω p ∂strip t D

lemma strip_eq (hD : MeasurableSet D) (T : ℝ≥0) :
    strip T D = (Clock.spaceTime T).restrict (Prod.snd ⁻¹' D) := by
  rw [strip,spaceTime_eq,Measure.restrict_congr_set Ioo_ae_eq_Ioc,Measure.prod_restrict,
    Measure.restrict_restrict (measurable_snd hD), Measure.volume_eq_prod ℝ ℝ]
  congr 1
  ext z
  simp [and_comm]

lemma time_mono (ht : t ≤ T) : Clock.spaceTime t ≤ Clock.spaceTime T := by
  rw [spaceTime_eq,spaceTime_eq]
  exact Measure.restrict_mono (preimage_mono
    (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ht))) le_rfl

lemma tested_agree (hD : MeasurableSet D) (hb : Multiplier F D b L)
    (Q : Rows A) (f : ℝ → ℝ) (t : ℝ≥0)
    (he : ∀ᵐ ω ∂P, ∀ᵐ p ∂strip T D, p.1.toNNReal ≤ σ ω → slice u ω p = slice v ω p) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, p.1.toNNReal ≤ σ ω →
      slice (testField D Q f t b u) ω p = slice (testField D Q f t b v) ω p := by
  rw [strip_eq hD] at he
  filter_upwards [he] with ω hw
  filter_upwards [(ae_restrict_iff' (measurable_snd hD)).mp hw] with p hp hs
  by_cases hz : p.2 ∈ D
  · have h := hp hz hs
    simp only [slice] at h
    simp only [slice,testField,h]
  · simp [slice,testField,hb.supp _ _ _ hz]

theorem deterministic [IsProbabilityMeasure P] [F.IsRightContinuous] (B : Integral P F T)
    (ha : ScalarAdapted B) (Q : Rows A) (hd : KernelDom Q) (hD : MeasurableSet D)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C)
    (hs : IsStoppingTime F (liftTime σ)) (hT : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hR : SameSource P D σ R R')
    (hu : Group16Stop.Mild P F T D A μ R c u (B.vector (drive A T b u) T))
    (hv : Group16Stop.Mild P F T D A μ R' c v (B.vector (drive A T b v) T))
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) (ht : t ≤ T) :
    ∀ᵐ ω ∂P, t ≤ σ ω → state B D Q μ R b c u f t ω = state B D Q μ R' b c v f t ω := by
  have he := fields B ha Q hD hb hc hs hT hR hu hv
  have hn := scalar_before B ha (test_input hd hD hf hm t hb hu.1)
    (test_input hd hD hf hm t hb hv.1) hs ht (tested_agree hD hb Q f t he)
  filter_upwards [hR,hn,tested_agree hD hc Q f t he] with ω hr h1 h2 h
  have hsub : Iic t ×ˢ D ⊆ Iic (σ ω) ×ˢ D := fun _ hh => ⟨hh.1.trans h,hh.2⟩
  have hrs : (R ω).toMeasure.restrict (Iic t ×ˢ D) = (R' ω).toMeasure.restrict (Iic t ×ˢ D) := by
    rw [← Measure.restrict_restrict_of_subset hsub,hr,Measure.restrict_restrict_of_subset hsub]
  have hd' : (∫ p, slice (testField D Q f t c u) ω p ∂strip t D) =
      ∫ p, slice (testField D Q f t c v) ω p ∂strip t D := by
    apply integral_congr_ae
    have ht' : ∀ᵐ p ∂Clock.spaceTime t, p.1.toNNReal ≤ t := by
      rw [spaceTime_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
      exact Real.toNNReal_le_iff_le_coe.mpr hp.2
    filter_upwards [h2.filter_mono (ae_mono ((strip_le t D).trans (time_mono ht))),
        ht'.filter_mono (ae_mono (strip_le t D))] with p h3 h4
    exact h3 (h4.trans h)
  rw [state,state,hrs,h1 h,hd']

end Unified.LinearInputs16.Unique
