import L13Wiener

/- The zero-extended heat step depends only on the spatial restriction
   of the input. Its operator norm is at most one on that restriction. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace OrderChain.Stability Unified.Conv
namespace OrderChain.Analytic
open Unified Unified.Conv Unified.Theory10 Unified.LinearInputs16 Unified.Physical27 SHEUnified.R2
set_option maxHeartbeats 750000

open OrderChain.Rank (H act)
open OrderChain.Spatial (heat heat_contract)
variable {D : Domain} {s t : ℝ≥0}

def weight (D : Domain) : ℝ → ℝ := (spatialDomain D).indicator (fun _ => (1:ℝ))

lemma weight_meas (D : Domain) : Measurable (weight D) :=
  measurable_const.indicator (spatialDomain_meas D)

lemma weight_bound (D : Domain) (x : ℝ) : |weight D x| ≤ 1 := by
  by_cases hx : x ∈ spatialDomain D <;> simp [weight,hx]

def mask (D : Domain) : H →L[ℝ] H :=
  Spatial.operator (weight_meas D) zero_le_one (weight_bound D)

lemma mask_ae (D : Domain) (x : H) :
    ⇑(mask D x) =ᵐ[volume] (spatialDomain D).indicator (⇑x) := by
  refine (Rank.act_ae (weight_meas D) (weight_bound D) x).trans ?_
  filter_upwards with y
  by_cases hy : y ∈ spatialDomain D <;> simp [weight,hy]

lemma mask_bound (D : Domain) (x : H) : ‖mask D x‖ ≤ ‖x‖ :=
  (Stability.act_norm (weight_meas D) zero_le_one (weight_bound D) x).trans
    (one_mul _).le

lemma kernel_support (D : Domain) {y : ℝ} (hy : y ∉ spatialDomain D) (z r : ℝ) :
    analyticKernel D r z y = 0 := by
  cases D with
  | none => exact (hy (Set.mem_univ y)).elim
  | some I =>
    simp only [analyticKernel]
    split
    · rw [analyticDirichletKernel,ite_eq_right (fun k => hy k.2)]
    rfl

abbrev op (hD : ValidDomain D) (s t : ℝ≥0) :=
  heat (analyticRows_dom D hD) s t

lemma formula (hD : ValidDomain D) (h : s < t) (x : H) :
    ∀ᵐ z ∂volume, op hD s t x z = ∫ y, analyticKernel D ((t:ℝ)-s) z y * x y := by
  rw [op,heat,dite_eq_left h]
  exact HeatStep.Kernel.formula _ _

lemma restrict (hD : ValidDomain D) (h : s < t) (x : H) :
    op hD s t (mask D x) = op hD s t x := by
  apply Lp.ext
  filter_upwards [formula hD h (mask D x),formula hD h x] with z he hf
  rw [he,hf]
  apply integral_congr_ae
  filter_upwards [mask_ae D x] with y hy
  by_cases hp : y ∈ spatialDomain D
  · rw [hy,indicator_of_mem hp]
  rw [kernel_support D hp,zero_mul,zero_mul]

theorem sharper (hD : ValidDomain D) (h : s < t) (x : H) :
    ‖op hD s t x‖ ≤ ‖mask D x‖ := by
  rw [← restrict hD h]
  exact heat_contract _ _ _ _

lemma lag_zero {r : ℝ≥0} {s t : ℕ → ℝ≥0}
    (hs : Tendsto s atTop (𝓝 r)) (ht : Tendsto t atTop (𝓝 r)) :
    Tendsto (fun n => (t n:ℝ)-s n) atTop (𝓝 0) := by
  have he := ((NNReal.continuous_coe.tendsto _).comp ht).sub
    ((NNReal.continuous_coe.tendsto _).comp hs)
  rw [sub_self] at he
  exact he

end OrderChain.Analytic
#check OrderChain.Analytic.sharper
#print axioms OrderChain.Analytic.mask
#print axioms OrderChain.Analytic.sharper
