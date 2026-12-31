import Actual.AtomicCLT
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev PlaneL := Lp ℝ 2 (volume : Measure Plane)

def ind (A : NoiseSet) : PlaneL := indicatorConstLp 2 A.measurable A.finiteVolume (1:ℝ)

theorem ind_inner (A B : NoiseSet) :
    ⟪ind A,ind B⟫ = volume.real (A.carrier ∩ B.carrier) := by
  simp [ind,L2.inner_indicatorConstLp_indicatorConstLp]

omit [DecidableEq ι] in
theorem ind_cov (A : ι → NoiseSet) (w : ι → ℝ) :
    ‖∑ i, w i • ind (A i)‖^2 =
      ∑ i, ∑ j, w i * w j * volume.real ((A i).carrier ∩ (A j).carrier) := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,ind_inner,mul_assoc,mul_left_comm]

theorem piece_norm (A : ι → NoiseSet) (w : ι → ℝ) :
    ‖∑ i, w i • ind (A i)‖^2 =
      ∑ s : ι → Bool, (weightSum w s)^2 * volume.real (piece A s).carrier := by
  rw [ind_cov]
  simp only [piece_cov,Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp only [pow_two,weightSum,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  cases s i <;> cases s j <;> simp [mul_comm]

theorem prod_limit (A : ι → NoiseSet) (w : ι → ℝ) (t : ℝ) :
    Tendsto (fun k => ∏ s : ι → Bool,
      expTerm (weightSum w s) (volume.real (piece A s).carrier) t k)
      atTop (𝓝 (Complex.exp (-((‖∑ i, w i • ind (A i)‖^2:ℝ):ℂ) * (t:ℂ)^2))) := by
  rw [piece_norm,Complex.ofReal_sum,← Finset.sum_neg_distrib,Finset.sum_mul,Complex.exp_sum]
  exact tendsto_finsetProd _ fun _ _ => expTerm_lim _ _ _

end SHEClosed.Actual.Tight
