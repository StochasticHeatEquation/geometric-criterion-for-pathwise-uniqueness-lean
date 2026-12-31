import L13Switch
import L13ImpulseTestOrder
import L13FiniteRank
import OrderTerminal

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.StabilityB
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open Unified.LinearInputs16
open Unified.LinearInputs16.Unique (cut cut_le cut_eq cut_cover cut_stop cut_bound)
open OrderChain.Gaussian (inputEnergy vectorErr same_W_vector_limit)
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {T : ℝ≥0} {u v b : ScalarField Ω} {D : Set ℝ} {A : Heat}
  {L η : ℝ} {σ τ : Ω → ℝ≥0} {μ : Start Ω} {R : Source Ω}

open OrderChain.Projection
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
variable {d d' : Ω → Plane → ℝ} {z : ScalarField Ω}


variable {B : Integral P F T}

open SHEUnified.R2
open OrderChain.Spread (base smooth spread_bound spread_exact smooth_mem base_mem raw spread)
variable {δ : Option (ℝ × ℝ)} {hδ : ValidDomain δ} {n : ℕ} {I : Inserts F n} {U : ℕ → ScalarField Ω}

open Unified.Physical27
open OrderChain.Analytic (domProof op)
open OrderChain.Terminal
open OrderChain.Rank (H)
open OrderChain.Spread (forcing forcing_mem forcing_meas forcing_order)
open scoped AnyRank.Stability
variable {δ' : Option (ℝ × ℝ)} {hδ' : ValidDomain δ'}
   {n' : ℕ} {J : Inserts F n'} {b' v' : ScalarField Ω} {L' : ℝ}
   {M : ℝ} {f : ℝ → ℝ} {t : ℝ≥0}

open OrderChain.Spread (early early_eval early_nonneg early_meas pulse run run_int run_pos free_bound)
open OrderChain.Impulse (rate rate_pos width width_pos lag_pos)

lemma early_integrable (hδ : ValidDomain δ) (r : Impulse.Time) (ν : FiniteMeasure ℝ)
    (s : ℝ) : Integrable (fun y => early hδ (s,y) r ν) volume := by
  simp only [early_eval]
  split
  next h => exact run_int hδ (sub_pos.mpr (lag_pos h)) ν
  exact integrable_zero _ _ _

lemma early_mass (hδ : ValidDomain δ) (r : Impulse.Time) (ν : FiniteMeasure ℝ)
    (s : ℝ) : (∫ y, early hδ (s,y) r ν) ≤ ν.toMeasure.real univ := by
  simp only [early_eval]
  split
  next h =>
    have ha := sub_pos.mpr (lag_pos h)
    exact (integral_mono (run_int hδ ha ν) (HeatStart.integrable ν ha)
      (free_bound hδ ha ν)).trans_eq (HeatStart.mass ν ha)
  simp only [integral_zero]
  exact measureReal_nonneg

lemma early_integrable_time (hδ : ValidDomain δ) (r : Impulse.Time)
    (ν : FiniteMeasure ℝ) (T : ℝ≥0) :
    Integrable (fun p => early hδ p r ν) (Clock.spaceTime T) := by
  have hm := (early_meas hδ r ν).stronglyMeasurable
  unfold Clock.spaceTime
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun s => early_integrable hδ r ν s,?_⟩
  refine Integrable.of_bound hm.norm.integral_prod_right'.aestronglyMeasurable (ν.toMeasure.real univ) ?_
  filter_upwards with s
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  simp only [Real.norm_of_nonneg (early_nonneg hδ _ r ν)]
  exact early_mass hδ r ν s

lemma pulse_mass (hδ : ValidDomain δ) (I : Inserts F n) (ω : Ω) (k : ℕ) (T : ℝ≥0) :
    Integrable (pulse hδ k I ω) (Clock.spaceTime T) := by
  unfold pulse Impulse.weighted
  apply integrable_finsetSum
  intro i _
  let r := I.time i ω
  let ν := I.mass i ω
  have hm := ((Spread.rate_meas k r.untopA).comp measurable_fst).mul (early_meas hδ r ν)
  refine ((early_integrable_time hδ r ν T).const_mul (1/width k)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (mul_nonneg (rate_pos _ _ _) (early_nonneg _ _ _ _))]
  refine mul_le_mul_of_nonneg_right ?_ (early_nonneg _ _ _ _)
  rw [rate]
  split
  · exact le_rfl
  exact one_div_nonneg.mpr (width_pos k).le

lemma pulse_off (hδ : ValidDomain δ) (I : Inserts F n) (ω : Ω) (k : ℕ) (s y : ℝ)
    (hy : y ∉ spatialDomain δ) : pulse hδ k I ω (s,y) = 0 := by
  unfold pulse Impulse.weighted
  apply Finset.sum_eq_zero
  intro i _
  apply mul_eq_zero_of_right
  rw [early_eval]
  split
  · cases δ with
    | none => exact (hy (mem_univ _)).elim
    | some I' =>
      change y ∉ Ioo I'.1 I'.2 at hy
      simp [run,analyticKernel,analyticDirichletKernel,hy]
  rfl

lemma forcing_support (hδ : ValidDomain δ) (I : Inserts F n) (ω : Ω) (k : ℕ) (s : ℝ) :
    Analytic.mask δ (forcing hδ I ω k s) = forcing hδ I ω k s := by
  apply Lp.ext
  filter_upwards [Analytic.mask_ae δ (forcing hδ I ω k s), Spread.forcing_ae hδ I ω k s]
    with y hy he
  rw [hy]
  by_cases h : y ∈ spatialDomain δ
  · exact indicator_of_mem h _
  rw [indicator_of_notMem h,he,pulse_off hδ I ω k s y h]

end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.pulse_mass
#print axioms OrderChain.StabilityB.forcing_support
