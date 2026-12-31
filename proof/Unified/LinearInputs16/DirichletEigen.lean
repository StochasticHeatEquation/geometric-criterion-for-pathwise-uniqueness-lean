import Unified.LinearInputs16.KilledSine
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
namespace Unified.LinearInputs16
open Unified.Theory10

def dirichletFreq (a b : ℝ) (n : ℕ) := (n+1:ℕ) * Real.pi / (b-a)
def dirichletMode (a b : ℝ) (n : ℕ) (y : ℝ) := Real.sin (dirichletFreq a b n * (y-a))

theorem dirichlet_freq_boundary {a b : ℝ} (hab : a < b) (n : ℕ) :
    Real.sin (dirichletFreq a b n * (b-a)) = 0 := by
  rw [dirichletFreq,div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
  exact Real.sin_nat_mul_pi (n+1)

theorem live_translate (a b x : ℝ) (T : ℝ≥0) :
    (interval a b).live ((T:ℝ),x) = (interval 0 (b-a)).live ((T:ℝ),x-a) := by
  ext w
  simp only [Window.live_iff,Real.toNNReal_coe]
  constructor <;> intro h r hr
  · have hh : a < x+w r ∧ x+w r < b := h r hr
    change 0 < x-a+w r ∧ x-a+w r < b-a
    constructor <;> linarith
  · have hh : 0 < x-a+w r ∧ x-a+w r < b-a := h r hr
    change a < x+w r ∧ x+w r < b
    constructor <;> linarith

theorem killed_dirichlet_eigen {a b x : ℝ} (hab : a < b) (hx : x ∈ Ioo a b) (T : ℝ≥0) (n : ℕ) :
    (∫ y, dirichletMode a b n y ∂(interval a b).trans canonicalWiener ((T:ℝ),x)) =
      Real.exp (-(T:ℝ)*(dirichletFreq a b n)^2/2) * dirichletMode a b n x := by
  have hxa : x-a ∈ Ioo 0 (b-a) := ⟨sub_pos.mpr hx.1,sub_lt_sub_right hx.2 a⟩
  let k := dirichletFreq a b n
  have he := killed_sine (a:=0) (b:=b-a) (x:=x-a) (k:=k) T hxa (by simp) (dirichlet_freq_boundary hab n)
  have h1 : Measurable (fun y : ℝ => Real.sin (k*y)) :=
    Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id)
  have h2 : Measurable (dirichletMode a b n) := by
    unfold dirichletMode
    exact Real.continuous_sin.measurable.comp (measurable_const.mul (measurable_id.sub measurable_const))
  change (∫ y, Real.sin (k*y) ∂(canonicalWiener.restrict ((interval 0 (b-a)).live ((T:ℝ),x-a))).map
    (endpoint ((T:ℝ),x-a))) = _ at he
  rw [integral_map (Window.eval_meas ((T:ℝ),x-a)).aemeasurable h1.aestronglyMeasurable] at he
  change (∫ y, dirichletMode a b n y ∂(canonicalWiener.restrict ((interval a b).live ((T:ℝ),x))).map
    (endpoint ((T:ℝ),x))) = _
  rw [integral_map (Window.eval_meas ((T:ℝ),x)).aemeasurable h2.aestronglyMeasurable,
    live_translate a b x T]
  have hh : (fun w : Traj => dirichletMode a b n (endpoint ((T:ℝ),x) w)) =
      fun w => Real.sin (k * endpoint ((T:ℝ),x-a) w) := by
    funext w
    unfold dirichletMode endpoint k
    simp only [Real.toNNReal_coe]
    congr 2
    ring
  rw [hh]
  exact he

end Unified.LinearInputs16
#print axioms Unified.LinearInputs16.killed_dirichlet_eigen
