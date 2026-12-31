import Unified.Theory05.ProductBayes
import Unified.Theory05.ProductMoment

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

variable [IsProbabilityMeasure P] [F.IsComplete P] {D : Ω → ℝ} {Z : ℝ≥0 → Ω → ℝ}
  {M : Fin d → ℝ≥0 → Ω → ℝ} {B : Fin d → NoiseSet}

/-- A whole family of exponential tilts under P gives the two compensated
products at every original stopping time. No Gaussian assumption under Q. -/
theorem Density.stop_products (h : Density D Z F P) (hz : StronglyAdapted F Z)
    (hd : ∀ᵐ ω ∂P, 0 < D ω) (ha : ∀ i, Adapted F (M i))
    (hc : ∀ i, ∀ᵐ ω ∂law P D, Continuous (fun t => M i t ω))
    (hq : ∀ c, Continuous (quad (clock B) c))
    (hp : ∀ c a, Martingale (fun t ω => Z t ω *
      probe (project M c) (quad (clock B) c) a t ω) F P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ) :
    (∀ i, Martingale (fun t ω => Z t ω * stoppedProcess (M i) τ t ω) F P) ∧
    ∀ i j, Martingale (fun t ω => Z t ω * stoppedProcess
      (fun s x => M i s x * M j s x - clock B i j s) τ t ω) F P := by
  have := h.probability
  have hac : P ≪ law P D := withDensity_absolutelyContinuous' h.meas.ennreal_ofReal.aemeasurable
    (hd.mono fun _ hw => (ENNReal.ofReal_pos.mpr hw).ne')
  have : F.IsComplete (law P D) := Filtration.IsComplete.of_absolutelyContinuous hac
  have hy (c : Fin d → ℝ) : Adapted F (project M c) :=
    fun t => Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (ha i t)
  have hm (c : Fin d → ℝ) := moments (q := quad (clock B) c) (P := law P D) (hy c)
    (fun a => h.transfer (h.weighted (Y := probe (project M c) (quad (clock B) c) a)
      (fun t => ((measurable_const.mul (hy c t)).sub measurable_const).exp) (hp c a)))
  let e (i : Fin d) := fun j => if j = i then (1:ℝ) else 0
  have he (i) : project M (e i) = M i := by funext t ω; simp [project,e]
  constructor
  · intro i
    apply h.pull_stop hz hd _ (hc i) hτ
    rw [← he i]
    exact (hm (e i)).1
  let H := fun i => mask (B i) (Ω := Ω)
  have hs (c) : Martingale (stoppedProcess (centered M H c c) τ) F (law P D) := by
    unfold centered
    simp only [H,gram_mask,← sq]
    apply Grid.sample (hm c).2 _ hτ
    filter_upwards [ae_all_iff.mpr hc] with ω hw
    have hr : Continuous (fun t => project M c t ω) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (hw i)
    exact (hr.pow 2).sub (hq c)
  intro i j
  apply h.pull hz
  have hx : centered M H (e i) (e j) = fun s x => M i s x * M j s x - clock B i j s := by
    funext t ω
    rw [centered,he,he]
    simp [gramPath,e,H,cov_mask]
  rw [← hx]
  exact polar hs _ _

#print axioms Density.stop_products
end Theory05.Walsh
