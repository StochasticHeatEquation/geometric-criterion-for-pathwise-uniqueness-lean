import L13Semigroup
import OrderImpulse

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

def run (D : Domain) (μ : FiniteMeasure ℝ) (a x : ℝ) :=
  ∫ y, analyticKernel D a y x ∂μ.toMeasure

lemma run_meas (D : Domain) (μ : FiniteMeasure ℝ) :
    Measurable (Function.uncurry (run D μ)) := by
  have h : Measurable (fun p : (ℝ × ℝ) × ℝ => analyticKernel D p.1.1 p.2 p.1.2) :=
    (analyticKernel_joint D).comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=μ.toMeasure)).measurable

lemma run_pos (hD : ValidDomain D) (ha : 0 < a) (μ : FiniteMeasure ℝ) (x : ℝ) :
    0 ≤ run D μ a x := integral_nonneg fun _ => nonneg hD ha _ _

lemma ker_bound (hD : ValidDomain D) (ha : 0 < a) (x y : ℝ) :
    ‖analyticKernel D a x y‖ ≤ (Real.sqrt (2 * Real.pi * a))⁻¹ := by
  refine (analyticKernel_dom D hD ha x y).trans ?_
  rw [heatKernel,ite_eq_left ha]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

lemma ker_int (hD : ValidDomain D) (ha : 0 < a) (μ : FiniteMeasure ℝ) (x : ℝ) :
    Integrable (fun y => analyticKernel D a y x) μ.toMeasure :=
  Integrable.of_bound ((analyticKernel_joint D).comp
    ((measurable_const.prodMk measurable_id).prodMk measurable_const)).aestronglyMeasurable _
    (ae_of_all _ fun y => ker_bound hD ha y x)

lemma run_order (hD : ValidDomain D) (hE : ValidDomain E)
    (h : spatialDomain D ⊆ spatialDomain E) (ha : 0 < a)
    (hμ : μ.toMeasure ≤ ν.toMeasure) (x : ℝ) : run D μ a x ≤ run E ν a x := by
  refine le_trans (integral_mono (ker_int hD ha μ x) (ker_int hE ha μ x)
    (fun y => monotone hD hE h ha y x)) ?_
  exact integral_mono_measure hμ (ae_of_all _ fun y => nonneg hE ha y x) (ker_int hE ha ν x)

lemma run_free (μ : FiniteMeasure ℝ) (a x : ℝ) : run none μ a x = HeatStart.evolve μ a x := by
  apply integral_congr_ae
  filter_upwards with y
  exact analyticKernel_symm none a y x

lemma free_bound (hD : ValidDomain D) (ha : 0 < a) (μ : FiniteMeasure ℝ) (x : ℝ) :
    run D μ a x ≤ HeatStart.evolve μ a x := by
  rw [← run_free]
  exact run_order hD (fun _ h => by cases h) (subset_univ _) ha le_rfl _

lemma run_int (hD : ValidDomain D) (ha : 0 < a) (μ : FiniteMeasure ℝ) :
    Integrable (run D μ a) volume :=
  (HeatStart.integrable μ ha).mono'
    ((run_meas D μ).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (run_pos hD ha μ x)).le.trans (free_bound hD ha μ x))

lemma run_mem (hD : ValidDomain D) (ha : 0 < a) (μ : FiniteMeasure ℝ) :
    MemLp (run D μ a) 2 volume := by
  have hm := run_int hD ha μ
  have hc (x : ℝ) : ‖run D μ a x‖ ≤ (Real.sqrt (2 * Real.pi * a))⁻¹ * μ.toMeasure.real univ :=
    norm_integral_le_of_norm_le_const (ae_of_all _ fun y => ker_bound hD ha y x)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  refine (hm.norm.const_mul ((Real.sqrt (2 * Real.pi * a))⁻¹ * μ.toMeasure.real univ)).mono' (hm.aestronglyMeasurable.pow 2)
    (ae_of_all _ fun x => ?_)
  rw [norm_pow,sq]
  exact mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _)

lemma exchange (hD : ValidDomain D) (ha : 0 < a) (μ : FiniteMeasure ℝ) (hf : MemLp f 2 volume) :
    (∫ y, run D μ a y * f y) =
      ∫ x, (∫ y, analyticKernel D a x y * f y) ∂μ.toMeasure := by
  let G := fun x y => analyticKernel D a x y * f y
  have hm : Measurable (fun p : ℝ × ℝ => analyticKernel D a p.1 p.2) :=
    (analyticKernel_joint D).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hG : Integrable (Function.uncurry G) (μ.toMeasure.prod volume) := by
    refine (integrable_prod_iff' (hm.aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.comp_snd (μ:=μ.toMeasure)))).mpr ?_
    refine ⟨ae_of_all _ fun y => (ker_int hD ha μ y).mul_const (f y),?_⟩
    refine ((run_mem hD ha μ).integrable_mul hf.norm).congr ?_
    filter_upwards with y
    change run D μ a y * ‖f y‖ = ∫ x, ‖analyticKernel D a x y * f y‖ ∂μ.toMeasure
    simp only [norm_mul,Real.norm_of_nonneg (nonneg hD ha _ _),integral_mul_const,run]
  refine Eq.trans ?_ (integral_integral_swap (f:=G) hG).symm
  apply integral_congr_ae
  filter_upwards with y
  simp only [G,integral_mul_const,run]

end OrderChain.Spread
#check OrderChain.Spread.exchange
#print axioms OrderChain.Spread.exchange
#print axioms OrderChain.Spread.run_order
