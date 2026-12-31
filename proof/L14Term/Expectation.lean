import L14Term.JointLimit
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open Unified.Local17 Unified.Local17.Physical
open SHEUnified.Group12 SHEUnified.Group12.Terminal
namespace SHEUnified.L14Term
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
attribute [local instance] SHEUnified.Group12.Terminal.fm_metrizable
universe v
variable {i : Option Stable.Index} {α γ : ℝ} {μ ν : FM}
    {x u : ℕ → ProbabilityMeasure FM} {X U : ProbabilityMeasure FM} {q : ℕ → Coupling}


local notation "mom" => Unified.Local17.Physical.moment
set_option maxHeartbeats 180000


def heat3 : ℝ →ᵇ ℝ := by
  let C := (Real.sqrt (2*Real.pi*3))⁻¹
  have b (x : ℝ) : heatKernel 3 x ≤ C := by
    rw [heatKernel,ite_eq_left (by norm_num : (0:ℝ) < 3)]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
  refine BoundedContinuousFunction.mkOfBound
    ⟨heatKernel 3,continuous_heatKernel (by norm_num)⟩ C ?_
  intro x y
  change dist (heatKernel 3 x) (heatKernel 3 y) ≤ C
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [b x,b y,heatKernel_nonneg 3 x,heatKernel_nonneg 3 y]

theorem ordered_nonneg (z : FM × FM) (ho : z ∈ ordered) :
    0 ≤ readGap heat3 z := by
  change 0 ≤ mom z.1 3 - mom z.2 3
  rw [← ordered_variation ho (by norm_num : (0:ℝ) < 3)]
  exact tail_nonneg _ _

theorem expectation {p : Coupling} {δ : FM} (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (hp : Connects (marginal hg (ν+δ)) (marginal hg ν) p) :
    Integrable (readGap heat3) p.toMeasure ∧
    (∫ z, readGap heat3 z ∂p.toMeasure) = mom δ 4 := by
  have hm (a : FM) (j : FM × FM → FM) (mj : Measurable j) (e : p.map j = marginal hg a) :
      Integrable (fun z => mom (j z) 3) p.toMeasure ∧
      (∫ z, mom (j z) 3 ∂p.toMeasure) = mom a 4 := by
    have eq : p.toMeasure.map j = orderedKernel.{0} i hg 1 a := congrArg ProbabilityMeasure.toMeasure e
    have h := ((actual_states (ordered_actual.{0} hg)).2.1 a).2.2 3 (by norm_num)
    unfold meanAt at h
    have ma : AEStronglyMeasurable (fun z : FM => mom z 3) (p.toMeasure.map j) := (moment_meas (by norm_num : (0:ℝ)<3)).aestronglyMeasurable
    rw [← eq,integrable_map_measure ma mj.aemeasurable,
      integral_map mj.aemeasurable ma,show ((1:ℝ≥0):ℝ) + 3 = 4 by norm_num] at h
    exact h
  obtain ⟨hx,ex⟩ := hm (ν+δ) Prod.fst measurable_fst hp.1
  obtain ⟨hu,eu⟩ := hm ν Prod.snd measurable_snd hp.2.1
  refine ⟨hx.sub hu,?_⟩
  change (∫ z, mom z.1 3 - mom z.2 3 ∂p.toMeasure) = _
  have add : mom (ν+δ) 4 = mom ν 4 + mom δ 4 :=
    integral_add_measure (moment_int ν (by norm_num : (0:ℝ)<4))
      (moment_int δ (by norm_num : (0:ℝ)<4))
  rw [integral_sub hx hu,ex,eu,add,add_sub_cancel_left]

theorem positive_threshold {p : Coupling} {δ : FM} (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (hp : Connects (marginal hg (ν+δ)) (marginal hg ν) p) {ε : ℝ} (he : 0 < ε) :
    p.toMeasure.real {z | ε ≤ readGap heat3 z} ≤ mom δ 4 / ε := by
  obtain ⟨hi,eq⟩ := expectation hg hp
  rw [le_div_iff₀' he]
  exact (mul_meas_ge_le_integral_of_nonneg
    (hp.2.2.mono fun z ho => ordered_nonneg z ho) hi ε).trans_eq eq

end SHEUnified.L14Term
end
#print axioms SHEUnified.L14Term.expectation
#print axioms SHEUnified.L14Term.positive_threshold
