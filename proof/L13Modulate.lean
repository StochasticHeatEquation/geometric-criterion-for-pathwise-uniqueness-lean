import L13StabilityB
import L13Mild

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


/-- The two deterministic convolutions themselves are predictable, even for
    simultaneous times, and no numerical value of an impulse is exposed
    before its stopping time. -/
def modulated (hD : ValidDomain D) (I : Inserts F n) (weight : ℝ → ℝ → ℝ) : ScalarField Ω :=
  fun t ω x => ∑ i, weight t (I.time i ω).untopA *
    early hD (t,x) (I.time i ω) (I.mass i ω)

theorem modulated_pred (hD : ValidDomain D) (I : Inserts F n) {weight : ℝ → ℝ → ℝ}
    (hweight : Measurable (Function.uncurry weight)) :
    PredictableField F (modulated hD I weight) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  change Measurable (fun p : (ℝ≥0 × Ω) × ℝ => ∑ i,
    weight (p.1.1:ℝ) (I.time i p.1.2).untopA *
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
  have hrate : Measurable (fun p => weight (t p) (r p)) := hweight.comp (ht.prodMk hr)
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


def base (hD : ValidDomain D) (I : Inserts F n) : ScalarField Ω :=
  fun t ω x => raw hD I ω (t,x)
def smooth (hD : ValidDomain D) (I : Inserts F n) (k : ℕ) : ScalarField Ω :=
  fun t ω x => spread hD k I ω (t,x)

lemma at_positive {u : Plane → ℝ} (T : ℝ≥0) :
    (fun p : Plane => u (p.1.toNNReal,p.2)) =ᵐ[Clock.spaceTime T] u := by
  rw [spaceTime_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
  have he : 0 < p.1 := hp.1
  rw [Real.coe_toNNReal _ he.le]

lemma base_mem (hD : ValidDomain D) (T : ℝ≥0) (I : Inserts F n) (P : Measure Ω) :
    Group16Stop.FieldL2 P F T (base hD I) := by
  constructor
  · have hp := modulated_pred hD I (weight:=fun _ _ => 1) measurable_const
    convert hp using 1
    funext t ω y
    simp only [modulated,base,raw,one_mul]
  exact ae_of_all _ fun ω => (raw_mem hD T I ω).ae_eq (at_positive T).symm

lemma smooth_mem (hD : ValidDomain D) (T : ℝ≥0) (I : Inserts F n) (P : Measure Ω) (k : ℕ) :
    Group16Stop.FieldL2 P F T (smooth hD I k) := by
  constructor
  · exact modulated_pred hD I (weight:=frac k) (by unfold Function.uncurry frac; fun_prop)
  filter_upwards with ω
  have ha : MemLp (spread hD k I ω) 2 (Clock.spaceTime T) := by
    refine (raw_mem hD T I ω).mono (spread_meas hD k I ω).aestronglyMeasurable ?_
    filter_upwards with p
    have h := spread_bound hD k I ω p
    rw [Real.norm_of_nonneg h.1,Real.norm_of_nonneg (h.1.trans h.2)]
    exact h.2
  exact ha.ae_eq (at_positive T).symm

theorem forcing_version (hD : ValidDomain D) (T : ℝ≥0) (I : Inserts F n) (P : Measure Ω) (k : ℕ) :
    AnyRank.Caps.HasVersion P F T (fun ω => forcing hD I ω k) := by
  refine ⟨process hD I k,⟨predictable hD I k,?_⟩,?_⟩
  · exact ae_of_all _ fun ω => (pulse_square hD T k I ω).ae_eq (at_positive T).symm
  filter_upwards with ω
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  unfold process
  rw [Real.coe_toNNReal _ hs.1.le]
  exact forcing_ae hD I ω k s

end OrderChain.Spread
#print axioms OrderChain.Spread.smooth_mem
#print axioms OrderChain.Spread.forcing_version
