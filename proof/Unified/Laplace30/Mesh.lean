import Unified.Laplace30.BorelRay
import Unified.Laplace30.SchemeLaw

/-! Actual mesh n+2, space cells, active indicators, piecewise constant
measure and cell averages. Weak convergence below is convergence of
the laws of states, independent of the Laplace test. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open SHEUnified.R3
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.Mesh
open Lattice

local instance : BorelSpace State := Theory15.stateBorel

def width (n : ℕ) : ℝ := 1 / ((n:ℝ) + 2)
theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

def sites (n : ℕ) : Finset ℤ :=
  Finset.Ico (-(((n : ℤ)+2)^2)) (((n : ℤ)+2)^2)

def cell (n : ℕ) (i : ℤ) : Set ℝ :=
  Ico ((i:ℝ)*width n) (((i:ℝ)+1)*width n)

open Classical in
def activity {α : ℝ} (r : Regularization α) (n : ℕ) (i : ℤ) : ℝ :=
  if ((i:ℝ)+1/2)*width n ∈ r.D then 1 else 0

theorem binary {α : ℝ} (r : Regularization α) (n : ℕ) :
    ∀ i ∈ sites n, activity r n i = 0 ∨ activity r n i = 1 := by
  intro i _
  unfold activity
  split <;> simp

def tile (n : ℕ) (i : ℤ) : State :=
  ⟨volume.restrict (cell n i),by unfold cell; infer_instance⟩

def rebuild (n : ℕ) (x : Profile) : State :=
  ∑ i ∈ sites n, (x i).toNNReal • tile n i

theorem continuous_rebuild (n : ℕ) : Continuous (rebuild n) := by
  unfold rebuild
  exact continuous_finsetSum _ fun i _ => (continuous_real_toNNReal.comp (continuous_apply i)).smul continuous_const

def test {f : ℝ → ℝ} {L : ℝ} (n : ℕ) (hf : Test f L) : Start (sites n) :=
  ⟨fun i => obs f (tile n i) / width n,
    fun _ _ => div_nonneg (hf.obs_nn _) (width_pos n).le⟩

theorem payoff_rebuild {n : ℕ} {x : Profile} (hx : x ∈ cone (sites n))
    {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) :
    payoff f (rebuild n x) = exp (-width n * ∑ i ∈ sites n, x i * (test n hf).val i) := by
  have he : obs f (rebuild n x) =
      width n * ∑ i ∈ sites n, x i * (test n hf).val i := by
    unfold obs rebuild
    rw [FiniteMeasure.toMeasure_sum,integral_finsetSum_measure
      (fun i _ => hf.int ((x i).toNNReal • tile n i)),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [FiniteMeasure.toMeasure_smul,integral_smul_nnreal_measure,NNReal.smul_def,
      Real.coe_toNNReal _ (hx _ hi),smul_eq_mul]
    change x i * obs f (tile n i) = width n * (x i * (obs f (tile n i) / width n))
    have hw := (width_pos n).ne'
    field_simp
  rw [payoff,he,neg_mul]

def law (n : ℕ) (R : Measure Profile) [IsProbabilityMeasure R] : ProbabilityMeasure State :=
  ⟨R.map (rebuild n),(Measure.isProbabilityMeasure_map_iff
    (continuous_rebuild n).measurable.aemeasurable).mpr inferInstance⟩

def starts (n : ℕ) (μ : State) := cells (cell n) (width n) μ

theorem starts_mem (n : ℕ) (μ : State) : starts n μ ∈ cone (sites n) :=
  fun _ _ => div_nonneg (NNReal.coe_nonneg _) (width_pos n).le

variable {P : Terminal} {R : ℕ → Profile → Measure Profile}

structure WeakPass (P : Terminal) (R : ℕ → Profile → Measure Profile) : Prop where
  prob : ∀ n x, x ∈ cone (sites n) → IsProbabilityMeasure (R n x)
  pos : ∀ n x, x ∈ cone (sites n) → ∀ᵐ z ∂R n x, z ∈ cone (sites n)
  weak : ∀ μ, ∀ ip : IsProbabilityMeasure (P μ),
    Tendsto (fun n => @law n (R n (starts n μ)) (prob n _ (starts_mem n μ))) atTop
      (𝓝 (asProbability (P μ) ip))

theorem tested (hw : WeakPass P R) (hp : ∀ μ, IsProbabilityMeasure (P μ))
    {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) (cf : Continuous f) (μ : State) :
    Tendsto (fun n => forward (sites n) (width n) (test n hf).val
      (R n) (starts n μ)) atTop (𝓝 (value P f μ)) := by
  have co : Continuous (obs f) :=
    FiniteMeasure.continuous_integral_of_continuous_of_norm_le L cf (fun x => by
      rw [Real.norm_of_nonneg (hf.nonneg x)]; exact hf.bound _)
  let G : State →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (payoff f)
    (Real.continuous_exp.comp co.neg) 1 (fun η => by rw [payoff,Real.norm_of_nonneg (exp_pos _).le]; exact hf.payoff_le _)
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hw.weak μ (hp μ)) G
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  change (∫ η, payoff f η ∂(R n (starts n μ)).map (rebuild n)) = _
  rw [integral_map (continuous_rebuild n).measurable.aemeasurable
    (show Measurable (payoff f) from hf.obs_meas.neg.exp).aestronglyMeasurable]
  exact integral_congr_ae ((hw.pos n _ (starts_mem n μ)).mono fun _ hz => payoff_rebuild hz hf)

def CutoffPass {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (r : Regularization α) (T : ℝ≥0) (R : ℕ → Profile → Measure Profile) : Prop :=
  ∀ n (f : Start (sites n)) (j : ℕ), Compared
    (model (represents_kappa r.positive ha.1 ha.2 hg.1 hg.2) (width_pos n)
      ha.1 (activity r n) (binary r n) j) r.ξ γ T f (R n)

theorem actual_order {α γ : ℝ} {ha : 1 < α ∧ α ≤ 2} {hg : 1/α ≤ γ ∧ γ < 1}
    {r : Regularization α} {T : ℝ≥0} (ht : 0 < T)
    (hp : ∀ μ, IsProbabilityMeasure (P μ)) (hm : OrdinaryMean P T)
    (hw : WeakPass P R) (hc : CutoffPass ha hg r T R)
    {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) :
    StartConvex (value P f) ∧ Multiplies (value P f) ∧ Decreases (value P f) := by
  refine all_borel_order hp hm ?_ hf
  intro g M htest cg _
  exact laplace_order_from_cells P g sites cell width width_pos
    (fun n => forward (sites n) (width n) (test n htest).val (R n))
    (fun n => lattice_dual_of_cutoff (width_pos n) r.positive ha.1 ha.2 hg.1 hg.2
      ht (activity r n) (binary r n) (test n htest) (R n) (hc n (test n htest)))
    (tested hw hp htest cg)

end Unified.Laplace30.Mesh
