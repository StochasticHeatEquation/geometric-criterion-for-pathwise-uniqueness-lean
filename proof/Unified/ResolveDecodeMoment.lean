import Unified.ResolveDecodeApprox

/-! Each polynomial approximant is a finite linear combination of the
supplied Laplace resolvents. Fubini holds also for restricted sample laws. -/
open MeasureTheory Set Filter Topology Real
noncomputable section
namespace Unified.Resolve.Decode

def combine (p : Polynomial ℝ) (R : ℕ → ℝ) :=
  ∑ n ∈ Finset.range (p.natDegree+1), p.coeff n * R n

theorem meas_combine (p : Polynomial ℝ) : Measurable (combine p) := by
  unfold combine
  fun_prop

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}

theorem int_combine (p : Polynomial ℝ) {R : ℕ → Ω → ℝ} (hi : ∀ n, Integrable (R n) P) :
    Integrable (fun ω => combine p (fun n => R n ω)) P :=
  integrable_finsetSum _ fun n _ => (hi n).const_mul (p.coeff n)

theorem combine_int (p : Polynomial ℝ) {R : ℕ → Ω → ℝ} (hi : ∀ n, Integrable (R n) P) :
    (∫ ω, combine p (fun n => R n ω) ∂P) = combine p (fun n => ∫ ω, R n ω ∂P) := by
  unfold combine
  rw [integral_finsetSum _ (fun n _ => (hi n).const_mul (p.coeff n))]
  simp only [integral_const_mul]

def moment (Y : ℝ → ℝ) (n : ℕ) := ∫ s, Y s * x s ^ n ∂ν

theorem avg_eq (t : ℝ) {Y : ℝ → ℝ} (hm : Measurable Y) (hb : ∀ s, ‖Y s‖ ≤ 1) (n : ℕ) :
    avg t Y n = combine (poly t n) (moment Y) := by
  rw [avg]
  have he (s : ℝ) : Y s * (poly t n).eval (x s) =
      combine (poly t n) (fun k => Y s * x s ^ k) := by
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum,combine]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp_rw [he]
  exact combine_int _ (R:=fun k s => Y s * x s ^ k)
    (fun k => (int_x k).bdd_mul hm.aestronglyMeasurable (ae_of_all ν hb))

variable {Y : ℝ × Ω → ℝ}

theorem meas_moment (hm : Measurable Y) (n : ℕ) :
    Measurable (fun ω => moment (fun s => Y (s,ω)) n) :=
  ((hm.mul ((mx.comp measurable_fst).pow_const n)).stronglyMeasurable.integral_prod_left'
    (μ:=ν)).measurable

theorem joint_int (P : Measure Ω) [IsFiniteMeasure P]
    (hm : Measurable Y) (hb : ∀ z, ‖Y z‖ ≤ 1) (n : ℕ) :
    Integrable (fun z => Y z * x z.1 ^ n) (ν.prod P) :=
  ((int_x n).comp_fst P).bdd_mul hm.aestronglyMeasurable (ae_of_all _ hb)

theorem moment_eq (P : Measure Ω) [IsFiniteMeasure P]
    (hm : Measurable Y) (hb : ∀ z, ‖Y z‖ ≤ 1) (n : ℕ) :
    (∫ ω, moment (fun s => Y (s,ω)) n ∂P) =
      ∫ s in Ioi (0:ℝ), exp (-((n:ℝ)+1)*s) * (∫ ω, Y (s,ω) ∂P) := by
  have hi := joint_int P hm hb n
  refine (integral_prod_symm _ hi).symm.trans ((integral_prod _ hi).trans ?_)
  rw [integral_ν]
  refine integral_congr_ae ?_
  filter_upwards with s
  simp only [integral_mul_const,x,← exp_natCast_mul]
  rw [show -((n:ℝ)+1)*s = -s + n*(-s) by ring,exp_add]
  ring

end Unified.Resolve.Decode
