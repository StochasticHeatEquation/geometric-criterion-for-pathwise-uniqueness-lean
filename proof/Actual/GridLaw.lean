import Actual.WeightedTiles
import Mathlib.MeasureTheory.Measure.LevyConvergence
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def sq (f : PlaneL) : ℝ≥0 := ⟨‖f‖^2,sq_nonneg _⟩

def draw (A : ArrayR) (p : Block) := (Real.sqrt 2)⁻¹ * readBlock A p

def GridLaw (P : Measure Ω) (R : Ω → ArrayR) : Prop :=
  ∀ {ι : Type} [Fintype ι] (p : ι → Block) (w : ι → ℝ),
    P.map (fun ω => ∑ i, w i * draw (R ω) (p i)) =
      gaussianReal 0 (sq (∑ i, w i • ind (band (p i))))

theorem gauss_scale (f : PlaneL) (t : ℝ) :
    charFun (gaussianReal 0 (sq f)) t =
      Complex.exp (-((‖f‖^2:ℝ):ℂ) * (((Real.sqrt 2)⁻¹ * t:ℝ):ℂ)^2) := by
  rw [charFun_gaussianReal]
  congr 1
  change _ - ((‖f‖^2:ℝ):ℂ) * (t:ℂ)^2/2 = _
  have he : (Real.sqrt 2:ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [Complex.ofReal_mul,mul_pow,Complex.ofReal_inv,inv_pow,he]
  push_cast
  ring

variable [IsProbabilityMeasure P] {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} (D : ∀ n, MarkedPRM δ (Pn n) (Fn n))
    {j : ℕ → ℕ} (hp : ∀ n, 0 < j n) (hj : Tendsto j atTop atTop)

include hj in
theorem grid_law {R : Ω → ArrayR}
    (law : TendstoInDistribution (fun n => Limit.raw (D n) (atomic δ (hp n))) atTop R Pn P) :
    GridLaw P R := by
  intro I hI p w
  classical
  let f : ArrayR → ℝ := fun A => ∑ i, w i * readBlock A (p i)
  have hf : Continuous f := by unfold f readBlock; fun_prop
  have ht := law.continuous_comp hf
  apply Measure.ext_of_charFun
  funext t
  have he : (fun ω => ∑ i, w i * draw (R ω) (p i)) =
      (fun ω => (Real.sqrt 2)⁻¹ * (f ∘ R) ω) := by
    funext ω
    simp only [draw,Function.comp_apply,f,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he,charFun_map_mul_comp ht.aemeasurable_limit,gauss_scale]
  apply tendsto_nhds_unique (ht.tendsto_charFun _)
  refine ((prod_limit (band ∘ p) w ((Real.sqrt 2)⁻¹ * t)).comp hj).congr'
    (Eventually.of_forall fun n => ?_)
  exact (linear_cf (D n) (hp n) p w _).symm

end SHEClosed.Actual.Tight
