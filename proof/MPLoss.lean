import L13Common
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology AnyRank.Stability
namespace AnyRank.MP
open OrderChain.Rank (H)
open Refinement Coordinate
set_option maxHeartbeats 500000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {R : Profile} {s t a b u : ℝ≥0} {i j : Fin R.width}


section
variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
def loss (x y : E) : ℝ := max (‖x‖^2 - 2*‖y‖^2) 0

lemma bound_loss {x y z : E} (h : ‖x‖ ≤ ‖y‖) :
    ‖loss x (y-z)‖ ≤ 2*‖z‖^2 := by
  have h' := h.trans (norm_le_norm_sub_add y z)
  rw [loss,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _),max_le_iff]
  constructor
  · nlinarith [sq_nonneg (‖y-z‖-‖z‖),norm_nonneg x]
  positivity

lemma energyLp (x : Lp E 2 μ) : ‖x‖ ^ 2 = ∫ ω, ‖x ω‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

lemma sqInt (x : Lp E 2 μ) : Integrable (fun ω => ‖x ω‖^2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp x).aestronglyMeasurable).mp (Lp.memLp x)

lemma lift_loss (x y : ℕ → Lp E 2 μ) (z : Lp E 2 μ)
    (hb : ∀ᵐ ω ∂μ, ∀ n, ‖x n ω‖ ≤ ‖y n ω‖)
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun n => loss (x n ω) (y n ω - z ω)) atTop (𝓝 0)) :
    Tendsto (fun n => loss (x n) (y n - z)) atTop (𝓝 0) := by
  let f := fun n ω => loss (x n ω) ((y n - z) ω)
  have hI : Integrable (fun ω => 2 * ‖z ω‖^2) μ := (sqInt z).const_mul _
  have mf (n : ℕ) : AEStronglyMeasurable (f n) μ := by
    unfold f loss
    exact (((sqInt (x n)).sub ((sqInt (y n-z)).const_mul 2)).sup
      (integrable_zero _ _ _)).aestronglyMeasurable
  have bf (n : ℕ) : ∀ᵐ ω ∂μ, ‖f n ω‖ ≤ 2*‖z ω‖^2 := by
    filter_upwards [hb,Lp.coeFn_sub (y n) z] with ω hω he
    unfold f
    rw [he,Pi.sub_apply]
    exact bound_loss (hω n)
  have lim : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hl,ae_all_iff.mpr fun n => Lp.coeFn_sub (y n) z] with ω hω he
    exact hω.congr' (Eventually.of_forall fun n => by exact congrArg (loss (x n ω)) (he n).symm)
  have hi := tendsto_integral_of_dominated_convergence (f:=fun _ => (0:ℝ)) _ mf hI bf lim
  rw [integral_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
    (fun _ => le_max_right _ _) ?_
  intro n
  have fi := hI.mono' (mf n) (bf n)
  unfold loss
  apply max_le _ (integral_nonneg fun ω => le_max_right _ _)
  rw [energyLp,energyLp,← integral_const_mul,← integral_sub (sqInt _) ((sqInt _).const_mul _)]
  exact integral_mono ((sqInt _).sub ((sqInt _).const_mul _)) fi fun _ => le_max_left _ _
end
#print axioms lift_loss
