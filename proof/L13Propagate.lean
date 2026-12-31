import L13ImpulseDomains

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

open OrderChain.Analytic (op formula)
variable {s t : ℝ≥0} {g : ℝ → ℝ}

lemma dual (hD : ValidDomain D) (ha : 0 < a) (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    (∫ x, f x * obs D g a x) = ∫ y, g y * obs D f a y := by
  let R := fun x y => f x * (analyticKernel D a x y * g y)
  have hm : Measurable (fun p : ℝ × ℝ => analyticKernel D a p.1 p.2) :=
    (analyticKernel_joint D).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hR : Integrable (Function.uncurry R) (volume.prod volume) := by
    refine (integrable_prod_iff (hf.aestronglyMeasurable.comp_fst.mul
      (hm.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd))).mpr ?_
    refine ⟨ae_of_all _ fun x => (((Analytic.row_mem hD ha x).integrable_mul hg).const_mul
      (f x)),?_⟩
    refine (hf.norm.integrable_mul (obs_mem hD ha hg.norm)).congr ?_
    filter_upwards with x
    change ‖f x‖ * obs D (fun y => ‖g y‖) a x = ∫ y, ‖f x * (analyticKernel D a x y * g y)‖
    simp only [obs,norm_mul,Real.norm_of_nonneg (nonneg hD ha _ _),integral_const_mul]
  refine Eq.trans ?_ ((integral_integral_swap (f:=R) hR).trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    simp only [R,obs,integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [obs,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [R]
  rw [analyticKernel_symm D a x y]
  ring

def vector (hD : ValidDomain D) (μ : FiniteMeasure ℝ) (a : ℝ) : H :=
  if ha : 0 < a then (run_mem hD ha μ).toLp _ else 0

lemma vector_ae (hD : ValidDomain D) (μ : FiniteMeasure ℝ) (ha : 0 < a) :
    ⇑(vector hD μ a) =ᵐ[volume] run D μ a := by
  rw [vector,dite_eq_left ha]
  exact (run_mem hD ha μ).coeFn_toLp

lemma vector_pair (hD : ValidDomain D) (μ : FiniteMeasure ℝ) (ha : 0 < a) (u : H) :
    ⟪u,vector hD μ a⟫ = ∫ x, run D μ a x * u x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vector_ae hD μ ha] with x hx
  rw [Real.inner_apply,hx,mul_comm]

theorem propagate (hD : ValidDomain D) (μ : FiniteMeasure ℝ) (ha : 0 < a) (h : s < t) :
    op hD s t (vector hD μ a) = vector hD μ (a+((t:ℝ)-s)) := by
  let b := (t:ℝ) - s
  have hb : 0 < b := sub_pos.mpr (NNReal.coe_lt_coe.mpr h)
  apply ext_inner_left ℝ
  intro u
  rw [vector_pair hD μ (add_pos ha hb),exchange hD (add_pos ha hb) μ (Lp.memLp u)]
  change _ = ∫ x, obs D (⇑u) (a+b) x ∂μ.toMeasure
  rw [← after hD ha hb μ (Lp.memLp u),← dual hD hb (Lp.memLp u) (run_mem hD ha μ)]
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [formula hD h (vector hD μ a)] with x hx
  rw [Real.inner_apply,hx]
  apply congrArg (u x * ·)
  apply integral_congr_ae
  filter_upwards [vector_ae hD μ ha] with y hy
  rw [hy]

end OrderChain.Spread
#check OrderChain.Spread.propagate
#print axioms OrderChain.Spread.dual
#print axioms OrderChain.Spread.propagate
