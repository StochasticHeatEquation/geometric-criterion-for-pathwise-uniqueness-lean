import L13Forcing

/- Actual full-line and Dirichlet impulses, with arbitrary finite
   starting measures. Singular atoms require formulas at every start. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace OrderChain.Stability Unified.Conv
namespace OrderChain.Spread
open Unified Unified.Conv Unified.Theory10 Unified.LinearInputs16 Unified.Physical27 SHEUnified.R2
open OrderChain.Rank (H)
open OrderChain.Analytic (nonneg monotone row_comp)
set_option maxHeartbeats 750000

variable {D E : Domain} {a b : ℝ} {μ ν : FiniteMeasure ℝ} {f : ℝ → ℝ}


open OrderChain.Impulse (width frac rate Time)
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} {T : ℝ≥0} {n l : ℕ} {I : Inserts F n} {J : Inserts F l}

open Unified.Group16Stop
variable {τ : Ω → WithTop ℝ≥0} {A : Set Ω}

lemma visible (hτ : IsStoppingTime F τ) (hA : MeasurableSet[hτ.measurableSpace] A) :
    MeasurableSet[F.predictable]
      {p : ℝ≥0 × Ω | τ p.2 < (p.1 : Time) ∧ p.2 ∈ A} := by
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  have he : {p : ℝ≥0 × Ω | τ p.2 < (p.1 : Time) ∧ p.2 ∈ A} =
      ⋃ n, Ioi (u n) ×ˢ (A ∩ {ω | τ ω ≤ (u n : Time)}) := by
    ext p
    constructor
    · rintro ⟨h,ha⟩
      have he' : ((τ p.2).untopA : Time) = τ p.2 := by
        rw [WithTop.untopA_eq_untop (ne_top_of_lt h),WithTop.coe_untop]
      have ht : (τ p.2).untopA < p.1 := WithTop.coe_lt_coe.mp (he'.trans_lt h)
      obtain ⟨z,⟨n,rfl⟩,hz⟩ := hu.exists_between ht
      exact mem_iUnion.mpr ⟨n,hz.2,ha,he'.symm.le.trans (WithTop.coe_le_coe.mpr hz.1.le)⟩
    intro h
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    exact ⟨lt_of_le_of_lt hn.2.2 (WithTop.coe_lt_coe.mpr hn.1),hn.2.1⟩
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    measurableSet_predictable_Ioi_prod (((hτ.measurableSet _).mp hA).2 (u n))

def reveal {E : Type*} [Zero E] (τ : Ω → WithTop ℝ≥0) (X : Ω → E) (p : ℝ≥0 × Ω) : E :=
  if τ p.2 < (p.1:Time) then X p.2 else 0

lemma revealed {E : Type*} [MeasurableSpace E] [Zero E] (hτ : IsStoppingTime F τ) {X : Ω → E}
    (hX : Measurable[hτ.measurableSpace] X) : Measurable[F.predictable] (reveal τ X) := by
  intro S hS
  have he : reveal τ X ⁻¹' S =
      {p : ℝ≥0 × Ω | τ p.2 < (p.1:Time) ∧ p.2 ∈ X ⁻¹' S} ∪
      ({p : ℝ≥0 × Ω | τ p.2 < (p.1:Time) ∧ p.2 ∈ (univ : Set Ω)}ᶜ ∩
        (fun _ : ℝ≥0 × Ω => (0:E)) ⁻¹' S) := by
    ext p
    change (if τ p.2 < (p.1:Time) then X p.2 else (0:E)) ∈ S ↔
      ((τ p.2 < (p.1:Time) ∧ X p.2 ∈ S) ∨ (¬(τ p.2 < (p.1:Time) ∧ p.2 ∈ (univ:Set Ω))) ∧ (0:E) ∈ S)
    by_cases h : τ p.2 < (p.1:Time)
    · rw [ite_eq_left h]
      simp only [and_iff_right h,mem_univ,not_true_eq_false,false_and,or_false]
    rw [ite_eq_right h]
    simp only [h,false_and,not_false_eq_true,true_and,false_or]
  rw [he]
  exact (visible hτ (hX hS)).union
    ((visible hτ MeasurableSet.univ).compl.inter (measurable_const hS))

/- The finite-kernel rescaling in Theory10.MassRead with arbitrary parameters. -/
lemma measure_integral {Z : Type*} [MeasurableSpace Z] {M : Z → FiniteMeasure ℝ}
    (hM : Measurable M) {G : Z × ℝ → ℝ} (hG : Measurable G) :
    Measurable (fun p => ∫ y, G (p,y) ∂(M p).toMeasure) := by
  let μ := fun p => (M p).toMeasure
  have hm : Measurable μ := measurable_subtypeVal.comp hM
  let r := fun p => μ p univ + 1
  have hr : Measurable r :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hm).add measurable_const
  have hp (p) : r p ≠ 0 := by unfold r; positivity
  have ht (p) : r p ≠ ∞ := ENNReal.add_ne_top.mpr ⟨measure_ne_top (M p).toMeasure _,by simp⟩
  let κ : ProbabilityTheory.Kernel Z ℝ :=
    ⟨fun p => (r p)⁻¹ • μ p, Measure.measurable_of_measurable_coe _ fun s hs =>
      hr.inv.mul ((Measure.measurable_coe hs).comp hm)⟩
  let : IsFiniteKernel κ := by
    refine ⟨1,by simp,?_⟩
    intro p
    change (r p)⁻¹ * μ p univ ≤ 1
    exact (mul_le_mul_right (show μ p univ ≤ r p from le_self_add) _).trans_eq
      (ENNReal.inv_mul_cancel (hp p) (ht p))
  have h' := (hG.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  convert hr.ennreal_toReal.mul h' using 1
  funext p
  change (∫ y, G (p,y) ∂μ p) = (r p).toReal * ∫ y, G (p,y) ∂(r p)⁻¹ • μ p
  rw [integral_smul_measure,smul_eq_mul,← mul_assoc,← ENNReal.toReal_mul,
    ENNReal.mul_inv_cancel (hp p) (ht p),ENNReal.toReal_one,one_mul]

def process (hD : ValidDomain D) (I : Inserts F n) (k : ℕ) : ScalarField Ω :=
  fun t ω x => pulse hD k I ω (t,x)

theorem predictable (hD : ValidDomain D) (I : Inserts F n) (k : ℕ) :
    PredictableField F (process hD I k) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  change Measurable (fun p : (ℝ≥0 × Ω) × ℝ => ∑ i,
    rate k (p.1.1:ℝ) (I.time i p.1.2).untopA *
      early hD (p.1.1,p.2) (I.time i p.1.2) (I.mass i p.1.2))
  apply Finset.measurable_fun_sum
  intro i _
  let M := fun p : (ℝ≥0 × Ω) × ℝ => reveal (I.time i) (I.mass i) p.1
  let r := fun p : (ℝ≥0 × Ω) × ℝ => NNReal.toReal (reveal (E:=ℝ≥0) (I.time i) (fun ω => (I.time i ω).untopA) p.1)
  let t := fun p : (ℝ≥0 × Ω) × ℝ => (p.1.1 : ℝ)
  have hM : Measurable M := (revealed (I.stop i) (I.known i)).comp measurable_fst
  have hr : Measurable r := NNReal.continuous_coe.measurable.comp
    ((revealed (X:=fun ω => (I.time i ω).untopA) (I.stop i) (I.stop i).measurable.untopA).comp measurable_fst)
  have ht : Measurable t := NNReal.continuous_coe.measurable.comp
    ((Picard.predictable_time (F:=F)).comp measurable_fst)
  have hrate : Measurable (fun p => rate k (t p) (r p)) :=
    Measurable.ite ((measurableSet_lt hr ht).inter
      (measurableSet_le ht (hr.add measurable_const))) measurable_const measurable_const
  have hg : Measurable (fun p : ((ℝ≥0 × Ω) × ℝ) × ℝ =>
      analyticKernel D (t p.1-r p.1) p.2 p.1.2) :=
    (analyticKernel_joint D).comp
      (((ht.sub hr).comp measurable_fst |>.prodMk measurable_snd).prodMk measurable_fst.snd)
  convert hrate.mul (measure_integral hM hg) using 1
  funext p
  by_cases h : I.time i p.1.2 < (p.1.1:Time)
  · simp only [Pi.mul_apply,early_eval,Real.toNNReal_coe,ite_eq_left h,run,t,r,M,reveal]
  simp only [Pi.mul_apply,early_eval,Real.toNNReal_coe,ite_eq_right h,t,r,M,reveal,
    FiniteMeasure.toMeasure_zero,integral_zero_measure,mul_zero]

end OrderChain.Spread
#check OrderChain.Spread.predictable
#print axioms OrderChain.Spread.predictable
