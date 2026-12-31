import L14Term.Far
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


open SHEUnified.Group12.Increment SHEUnified.ZoomBridge

def trigger (a : ℝ) (y : FM) := {z : FM × FM | a*mom y 4 ≤ mom z.1 1 - mom z.2 1}

theorem near_zero (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) {a : ℝ} (ha : 0 < a) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y : FM, y ≠ 0 → mom x 4 ≤ r → mom y 4 ≤ r →
      ∀ p : Coupling, Connects (marginal hg (x+y)) (marginal hg x) p →
        p.toMeasure.real (trigger a y) ≤ a/2 := by
  let K := orderedKernel.{0} i hg
  let actual := ordered_actual.{0} hg
  letI : ∀ t, IsMarkovKernel (K t) := atStart.markov (actual_states actual).1
  let ell := a^2/4
  have pl : 0 < ell := by unfold ell; positivity
  obtain ⟨R,_,out⟩ := narrow_outside (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)<3) pl
  obtain ⟨D,S,pd,ps,z⟩ := Theory03.power_unit_survival actual
  obtain ⟨B,pb,bill⟩ := bill_cover (by linarith : 0 ≤ S) pd.le R
  let r := a/(8*(B+1))
  have pr : 0 < r := by unfold r; positivity
  refine ⟨r,pr,?_⟩
  intro x y ny hx hy p hp
  let A : Set (FM × FM) := Prod.fst ⁻¹' (Drift.occupied R)
  let E := {w : FM × FM | 4*mom y 4/a ≤ mom w.1 3 - mom w.2 3}
  have pm : 0 < mom y 4 := moment_pos ⟨y,ny⟩ (by norm_num)
  have xlaw : p.toMeasure.map Prod.fst = K 1 (x+y) :=
    congrArg ProbabilityMeasure.toMeasure hp.1
  have first : p.toMeasure.real A ≤ a/4 := by
    unfold A
    rw [← map_measureReal_apply measurable_fst (Drift.occ_meas R),xlaw]
    apply le_trans (bill _ _ (z (x+y)))
    have add : mom (x+y) 4 = mom x 4 + mom y 4 :=
      integral_add_measure (moment_int x (by norm_num : (0:ℝ)<4))
        (moment_int y (by norm_num : (0:ℝ)<4))
    have er : r * (8*(B+1)) = a := div_mul_cancel₀ _ (by positivity)
    rw [add]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hx hy) pb]
  have second : p.toMeasure.real E ≤ a/4 := by
    apply le_trans (positive_threshold hg hp (show 0 < 4*mom y 4/a by positivity))
    field_simp
    <;> linarith
  have inc : trigger a y ≤ᵐ[p.toMeasure] A ∪ E := by
    filter_upwards [hp.2.2] with w ho
    intro h
    by_cases hw : w ∈ A
    · exact Or.inl hw
    apply Or.inr
    have zero : w.1.toMeasure (Icc (-R) R) = 0 :=
      nonpos_iff_eq_zero.mp (le_of_not_gt hw)
    have eq : w.1.toMeasure (Icc (-R) R) = w.2.toMeasure (Icc (-R) R) :=
      le_antisymm (zero.trans_le bot_le) (ho _)
    have e := ordered_exterior zero_lt_one (by norm_num : (0:ℝ)<3) ho eq out
    rw [ordered_variation ho zero_lt_one,ordered_variation ho (by norm_num : (0:ℝ)<3)] at e
    have u := le_trans (show a*mom y 4 ≤ mom w.1 1 - mom w.2 1 from h) e
    change 4*mom y 4/a ≤ mom w.1 3 - mom w.2 3
    apply (mul_le_mul_iff_right₀ pl).mp
    refine le_trans ?_ u
    unfold ell
    field_simp
    <;> linarith
  have v : p.toMeasure.real (trigger a y) ≤ p.toMeasure.real (A ∪ E) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae inc)
  exact (v.trans ((measureReal_union_le A E).trans (add_le_add first second))).trans_eq (by ring)

end SHEUnified.L14Term
end
#print axioms SHEUnified.L14Term.near_zero
