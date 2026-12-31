import L14Term.Endpoint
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


theorem physical_tail {δ : FM} {p : Coupling}
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (hp : Connects (marginal hg (ν+δ)) (marginal hg ν) p)
    {D : ℝ} (hd : 0 < D) {ε : ℝ} (he : 0 < ε) :
    p.toMeasure.real {z | ε ≤ mom z.1 D - mom z.2 D} ≤ mom δ (1+D) / ε := by
  have hm (a : FM) (j : FM × FM → FM) (mj : Measurable j) (e : p.map j = marginal hg a) :
      Integrable (fun z => mom (j z) D) p.toMeasure ∧
      (∫ z, mom (j z) D ∂p.toMeasure) = mom a (1+D) := by
    have eq : p.toMeasure.map j = orderedKernel.{0} i hg 1 a := congrArg ProbabilityMeasure.toMeasure e
    have h := ((actual_states (ordered_actual.{0} hg)).2.1 a).2.2 D hd
    unfold meanAt at h
    have ma : AEStronglyMeasurable (fun z : FM => mom z D) (p.toMeasure.map j) := (moment_meas hd).aestronglyMeasurable
    rw [← eq,integrable_map_measure ma mj.aemeasurable,
      integral_map mj.aemeasurable ma,show ((1:ℝ≥0):ℝ) + D = (1+D) by norm_num] at h
    exact h
  obtain ⟨hx,ex⟩ := hm (ν+δ) Prod.fst measurable_fst hp.1
  obtain ⟨hu,eu⟩ := hm ν Prod.snd measurable_snd hp.2.1

  let f := fun z : FM × FM => mom z.1 D - mom z.2 D
  have nn : 0 ≤ᵐ[p.toMeasure] f := hp.2.2.mono fun z h =>
    (tail_nonneg (variation z.1 z.2) D).trans_eq (ordered_variation h hd)
  have int : Integrable f p.toMeasure := hx.sub hu
  have add : mom (ν+δ) (1+D) = mom ν (1+D) + mom δ (1+D) :=
    integral_add_measure (moment_int ν (by positivity : (0:ℝ)<1+D))
      (moment_int δ (by positivity : (0:ℝ)<1+D))
  rw [le_div_iff₀' he]
  refine (mul_meas_ge_le_integral_of_nonneg nn int ε).trans_eq ?_
  unfold f
  rw [integral_sub hx hu,ex,eu,add,add_sub_cancel_left]

theorem finite_far {δ : FM} (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (nd : δ ≠ 0) {a : ℝ} (ha : 0 < a)
    (far : mom δ 2 ≤ a^2/2 * mom δ 4) :
    ∀ᶠ n in atTop, ∃ p, Connects (finite i hg (ν+δ) n) (finite i hg ν n) p ∧
      p.toMeasure.real {z | a * mom δ 4 < mom z.1 1 - mom z.2 1} ≤ a := by
  have le : ν.toMeasure ≤ (ν+δ).toMeasure :=
    fun s => show ν.toMeasure s ≤ ν.toMeasure s + δ.toMeasure s from le_self_add
  choose q links using finite_ordered hg le
  have p4 : 0 < mom δ 4 := moment_pos ⟨δ,nd⟩ (by norm_num)
  have b (p : Coupling) (cp : Connects (marginal hg (ν+δ)) (marginal hg ν) p) :
      p.toMeasure.real {z | a * mom δ 4 ≤ mom z.1 1 - mom z.2 1} ≤ a/2 := by
    refine (physical_tail hg cp zero_lt_one (mul_pos ha p4)).trans ?_
    rw [div_le_iff₀ (by positivity : 0 < a * mom δ 4),one_add_one_eq_two]
    exact far.trans_eq (by ring)
  have hc := isClosed_le (continuous_const (y:=a * mom δ 4)) (heat_gap_cont zero_lt_one)
  have bound := upper_on_closed (finite_tendsto hg (ν+δ)) (finite_tendsto hg ν)
    links hc (half_pos ha).le b (half_pos ha)
  filter_upwards [bound] with n hn
  rw [add_halves] at hn
  exact ⟨q n,links n,(measureReal_mono (μ:=(q n).toMeasure)
    (show {z : FM × FM | a * mom δ 4 < mom z.1 1 - mom z.2 1} ⊆
      {z | a * mom δ 4 ≤ mom z.1 1 - mom z.2 1} from
        fun z h => (show a * mom δ 4 < mom z.1 1 - mom z.2 1 from h).le)).trans hn⟩

end SHEUnified.L14Term
end
#print axioms SHEUnified.L14Term.physical_tail
#print axioms SHEUnified.L14Term.finite_far
