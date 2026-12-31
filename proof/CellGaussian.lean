import CellCross
import CellDirection
import CMRead

/-! Gaussian cell sign for an ordinary causal grid solution on the actual
canonical record. The given filtered realization may lack a
pathwise shift. We transfer from the canonical experiment to it. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open Unified.Theory11 SHEUnified.R4 SHEClosed.Actual.Tight
namespace DotCM.Cells
open Canon
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {S : Finset ℤ} (W : WhiteNoise P F) (M : Model S)

abbrev trivialLaw : Measure Unit := Measure.dirac ()
abbrev Experiment := Sample W trivialLaw

def coordinate (j : S) (t : ℝ≥0) (x : Experiment W) :=
  noise W trivialLaw (cell M j 0 t) x / Real.sqrt M.l

def pathRead (X : ℝ≥0 → NoiseRecord → State S) (t : ℝ≥0) (x : Experiment W) :=
  X t (input W trivialLaw x).1

theorem cell_noise_sign_gaussian (i : S) {a b v : ℝ≥0} (hab : a < b) (hbv : b ≤ v)
    {D : Ω → ℝ} {C : ℝ} (hc : 0 ≤ C) (hD : ∀ᵐ ω ∂P, D ω ∈ Icc 0 C)
    (hd : Measurable[aug P (W.rawFiltration a)] D)
    {Ψ : State S → ℝ} (hΨ : Measurable Ψ) (hdec : Antitone Ψ) {K : ℝ} (hb : ∀ x, ‖Ψ x‖ ≤ K)
    {Z : S → ℝ≥0 → Ω → ℝ} (hw : ∀ j, CellBrownian P F (Z j))
    (hz : ∀ j t, ∀ᵐ ω ∂P, W.value (cell M j 0 t) ω / Real.sqrt M.l = Z j t ω)
    {x₀ : State S} (_hp : 0 ≤ x₀)
    (X : ℝ≥0 → NoiseRecord → State S) (hy : Measurable (X v))
    (hu : GaussianGridSolution (law W trivialLaw) (history W trivialLaw) (coordinate W M)
      M.l M.e M.b 0 (pathRead W X))
    (h0 : ∀ᵐ x ∂law W trivialLaw, pathRead W X 0 x = x₀) :
    (∫ ω, D ω * (Real.sqrt 2 * W.value (cell M i a b) ω) * Ψ (X v (totalWhite W ω)) ∂P) ≤ 0 := by
  let g := fun _ : Ω => ()
  have hg : Measurable[F 0] g := measurable_const
  have hl : P.map g = trivialLaw := by rw [show g = fun _ : Ω => () from rfl,
    Measure.map_const,measure_univ,one_smul]
  have hi : IndepFun (totalWhite W) g P := indepFun_const_right _ _
  let R := readInput W trivialLaw g
  let U := fun t ω => pathRead W X t (R ω)
  have hR : MeasurePreserving R P (law W trivialLaw) := input_mp W trivialLaw hg hl hi
  have hA := input_at W trivialLaw hg hl hi
  obtain ⟨L,hL⟩ := M.lip
  have hZ (j : S) (t : ℝ≥0) : ∀ᵐ ω ∂P, coordinate W M j t (R ω) =
      Z j t ω + primitive (fun _ => 0) t := by
    filter_upwards [hz j t] with ω h
    rw [primitive,intervalIntegral.integral_zero,add_zero]
    exact h
  have hU : GaussianGridSolution P F Z M.l M.e M.b 0 U := by
    have he := Cross.grid_pull hR.measurable hR.quasiMeasurePreserving hA hw
      hL.continuous hu (d:=0) (fun _ => measurable_const)
        (fun _ => ⟨0,fun _ => (norm_zero : ‖(0:ℝ)‖ = 0).le⟩) hZ
    rw [show Cross.pushed M.l (0 : S → ℝ≥0 → ℝ) = 0 from by
      funext j t; simp [Cross.pushed]] at he
    exact he
  refine gaussian_cell_sign M i hab hbv hc hD hΨ hdec hb W hd hw hy hU
    (ae_of_all _ fun _ => rfl) ?_
  intro r hr
  let φ := r • unitCell (cell M i a b)
  let T' := readPlus W trivialLaw g φ
  let d := speed M i a b r
  have hq : QuasiMeasurePreserving T' P (law W trivialLaw) :=
    readPlus_qmp W trivialLaw hg hl hi φ
  have hm : Measurable T' := (measurable_T W trivialLaw φ).comp hR.measurable
  have ha := readPlus_at W trivialLaw hg hl hi φ
  have he (j : S) (t : ℝ≥0) : ∀ᵐ ω ∂P, coordinate W M j t (T' ω) =
      Z j t ω + primitive (fun s => d j s.toNNReal) t := by
    filter_upwards [hz j t] with ω h
    change (W.value (cell M j 0 t) ω + ⟪ind (cell M j 0 t),φ⟫) / Real.sqrt M.l = _
    rw [add_div,h]
    exact congrArg (Z j t ω + ·) (speed_integral M i a b r j t).symm
  have hv := Cross.grid_pull hm hq ha hw hL.continuous hu (d:=d)
    (speed_meas M i a b r) (speed_bound M i a b r) he
  refine ⟨_,_,fun j t => mul_nonneg (Real.sqrt_nonneg _) (speed_nonneg M i a b r hr j t),
    fun j => measurable_const.mul (speed_meas M i a b r j),?_,hv,?_,ae_of_all _ fun _ => rfl⟩
  · intro j
    obtain ⟨A,hb'⟩ := speed_bound M i a b r j
    exact ⟨Real.sqrt (2/M.l)*A,fun t => mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hb' t)) (Real.sqrt_nonneg _)⟩
  · filter_upwards [hR.quasiMeasurePreserving.ae h0,hq.ae h0] with ω e e' j
    exact le_of_eq (congrFun (e.trans e'.symm) j)

end DotCM.Cells
#check @DotCM.Cells.cell_noise_sign_gaussian
#print axioms DotCM.Cells.cell_noise_sign_gaussian
