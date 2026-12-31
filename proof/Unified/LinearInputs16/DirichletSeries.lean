import Unified.LinearInputs16.DirichletOrthogonal
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace BigOperators
namespace Unified.LinearInputs16

def dirichletDecay (a b : ℝ) (T : ℝ≥0) (n : ℕ) : ℝ :=
  Real.exp (-(T:ℝ)*(dirichletFreq a b n)^2/2)

def dirichletTerm (a b : ℝ) (T : ℝ≥0) (x : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  dirichletDecay a b T n * dirichletMode a b n x * dirichletMode a b n y

def dirichletSeries (a b : ℝ) (T : ℝ≥0) (x y : ℝ) : ℝ :=
  2/(b-a) * ∑' n : ℕ, dirichletTerm a b T x n y

theorem dirichletDecay_summable {a b : ℝ} (hab : a < b) {T : ℝ≥0} (hT : 0 < T) :
    Summable (dirichletDecay a b T) := by
  let q : ℝ := Real.pi/(b-a)
  have hq : 0 < q := div_pos Real.pi_pos (sub_pos.mpr hab)
  let C : ℝ := (T:ℝ)*q^2/2
  have hC : 0 < C := by positivity
  have hs : Summable (fun n : ℕ => (Real.exp (-C))^n) :=
    summable_geometric_of_norm_lt_one (by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hC))
  refine Summable.of_nonneg_of_le (fun n => Real.exp_nonneg _) (fun n => ?_) hs
  rw [dirichletDecay,← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have he : -(T:ℝ)*(dirichletFreq a b n)^2/2 = -C*((n:ℝ)+1)^2 := by
    unfold dirichletFreq C q
    push_cast
    ring
  rw [he]
  have hn : (n:ℝ) ≤ ((n:ℝ)+1)^2 := by nlinarith [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]
  nlinarith [mul_le_mul_of_nonneg_left hn hC.le]

theorem dirichletMode_bound (a b : ℝ) (n : ℕ) (y : ℝ) :
    ‖dirichletMode a b n y‖ ≤ 1 := Real.abs_sin_le_one _

theorem dirichletTerm_bound (a b : ℝ) (T : ℝ≥0) (x : ℝ) (n : ℕ) (y : ℝ) :
    ‖dirichletTerm a b T x n y‖ ≤ dirichletDecay a b T n := by
  have hp : 0 ≤ dirichletDecay a b T n := Real.exp_nonneg _
  rw [dirichletTerm,norm_mul,norm_mul,Real.norm_of_nonneg hp]
  exact (mul_le_of_le_one_right (mul_nonneg hp (norm_nonneg _)) (dirichletMode_bound a b n y)).trans
    (mul_le_of_le_one_right hp (dirichletMode_bound a b n x))

theorem dirichletTerm_continuous (a b : ℝ) (T : ℝ≥0) (x : ℝ) (n : ℕ) :
    Continuous (dirichletTerm a b T x n) :=
  continuous_const.mul (dirichletMode_continuous a b n)

theorem dirichletSeries_continuous {a b : ℝ} (hab : a < b) {T : ℝ≥0} (hT : 0 < T) (x : ℝ) :
    Continuous (dirichletSeries a b T x) :=
  continuous_const.mul (continuous_tsum (dirichletTerm_continuous a b T x)
    (dirichletDecay_summable hab hT) (dirichletTerm_bound a b T x))

theorem dirichletSeries_symm (a b : ℝ) (T : ℝ≥0) (x y : ℝ) :
    dirichletSeries a b T x y = dirichletSeries a b T y x := by
  have he : (fun n => dirichletTerm a b T x n y) = (fun n => dirichletTerm a b T y n x) := by
    funext n
    unfold dirichletTerm
    ring
  unfold dirichletSeries
  rw [he]

theorem dirichletSeries_bound {a b : ℝ} (hab : a < b) {T : ℝ≥0} (hT : 0 < T) (x y : ℝ) :
    ‖dirichletSeries a b T x y‖ ≤ (2/(b-a)) * ∑' n, dirichletDecay a b T n := by
  have hs := dirichletDecay_summable hab hT
  have hb := dirichletTerm_bound a b T x
  have hn : Summable (fun n => ‖dirichletTerm a b T x n y‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hb n y) hs
  rw [dirichletSeries,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2/(b-a))]
  exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (fun n => hb n y) hs)) (by positivity)

theorem dirichletSeries_moment {a b : ℝ} (hab : a < b) {T : ℝ≥0} (hT : 0 < T) (x : ℝ) (m : ℕ) :
    (∫ y in Ioo a b, dirichletSeries a b T x y * dirichletMode a b m y) =
      dirichletDecay a b T m * dirichletMode a b m x := by
  classical
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  let f : ℕ → ℝ → ℝ := fun n y => dirichletTerm a b T x n y * dirichletMode a b m y
  have hμ : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Ioo]⟩
  have hF (n : ℕ) : Continuous (f n) := (dirichletTerm_continuous a b T x n).mul (dirichletMode_continuous a b m)
  have hB (n : ℕ) (y : ℝ) : ‖f n y‖ ≤ dirichletDecay a b T n := by
    rw [show f n y = dirichletTerm a b T x n y * dirichletMode a b m y from rfl,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (dirichletMode_bound a b m y)).trans (dirichletTerm_bound a b T x n y)
  have hI (n : ℕ) : Integrable (f n) μ :=
    (integrable_const (dirichletDecay a b T n)).mono' (hF n).measurable.aestronglyMeasurable (ae_of_all _ (hB n))
  have hSum : Summable (fun n => ∫ y, ‖f n y‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      ((dirichletDecay_summable hab hT).mul_right (μ.real univ))
    rw [← Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun y => by rw [norm_norm]; exact hB n y)
  have hE (y : ℝ) : dirichletSeries a b T x y * dirichletMode a b m y =
      (2/(b-a)) * ∑' n, f n y := by
    unfold dirichletSeries f
    rw [mul_assoc,← tsum_mul_right]
  change (∫ y, dirichletSeries a b T x y * dirichletMode a b m y ∂μ) = _
  simp only [hE,integral_const_mul]
  rw [← integral_tsum_of_summable_integral_norm hI hSum]
  have hh (n : ℕ) : (∫ y, f n y ∂μ) =
      if n=m then dirichletDecay a b T n * dirichletMode a b n x * ((b-a)/2) else 0 := by
    have hE' (y : ℝ) : f n y = (dirichletDecay a b T n * dirichletMode a b n x) *
        (dirichletMode a b n y * dirichletMode a b m y) := by unfold f dirichletTerm; ring
    simp only [hE',integral_const_mul]
    rw [show (∫ y, dirichletMode a b n y * dirichletMode a b m y ∂μ) =
      ∫ y in Ioo a b, dirichletMode a b n y * dirichletMode a b m y from rfl,
      dirichletMode_orthogonal hab]
    split_ifs <;> simp
  simp only [hh,tsum_ite_eq]
  field_simp [sub_ne_zero.mpr hab.ne']

end Unified.LinearInputs16
#print axioms Unified.LinearInputs16.dirichletSeries_moment
#print axioms Unified.LinearInputs16.dirichletSeries_symm
#print axioms Unified.LinearInputs16.dirichletSeries_continuous
