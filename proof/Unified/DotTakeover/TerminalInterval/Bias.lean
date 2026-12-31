import Unified.DotTakeover.TerminalInterval.Order
import Unified.Local18.TailGrid
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Change measure only on observations measurable by the tested time.
The sole divisor is the deterministic initial mass, never M at the cut. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open Unified.Local16
open Unified.Local17.Physical (powerIndex)
open scoped NNReal ENNReal
namespace Unified.TerminalInterval
universe v

section Events
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t : ℝ≥0} {X Y : Paths.Process Ω} {l M : ℝ}

theorem likelihood_read (mart : Martingale (ratio X Y l) F P)
    (nn : ∀ᵐ w ∂P, 0 ≤ ratio X Y l 2 w)
    (ht : t ≤ 2) {B : Set Ω} (hB : MeasurableSet[F t] B)
    {A : Ω → ℝ} (ma : Measurable[F t] A) (ba : ∀ w, ‖A w‖ ≤ M) :
    (∫ w in B, A w ∂Bias.law P (ratio X Y l) 2) =
      (∫ w in B, massDifference X Y w t * A w ∂P) / l := by
  let D := ratio X Y l
  have h2 : Integrable (D 2) P := mart.integrable 2
  have hi : Integrable (D 2 * A) P :=
    h2.mul_bdd (ma.mono (F.le t) le_rfl).aestronglyMeasurable (ae_of_all _ ba)
  have hp : P[D 2 * A | F t] =ᵐ[P] D t * A :=
    (condExp_mul_of_stronglyMeasurable_right ma.stronglyMeasurable hi h2).trans
      ((mart.condExp_ae_eq ht).mul EventuallyEq.rfl)
  calc
    _ = ∫ w in B, (D 2 * A) w ∂P := by
      rw [Bias.law,restrict_withDensity (F.le t _ hB),
        integral_withDensity_eq_integral_toReal_smul
          ((mart.1 2).measurable.mono (F.le _) le_rfl).ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae nn] with w hw
      simp only [D,Pi.mul_apply,ENNReal.toReal_ofReal hw,smul_eq_mul]
    _ = ∫ w in B, P[D 2 * A | F t] w ∂P := (setIntegral_condExp (F.le t) hi hB).symm
    _ = ∫ w in B, (D t * A) w ∂P := integral_congr_ae (ae_restrict_of_ae hp)
    _ = _ := by
      rw [← integral_div]
      apply integral_congr_ae
      filter_upwards with w
      exact div_mul_eq_mul_div _ _ _

theorem bias_of_cond_gap (mart : Martingale (ratio X Y l) F P)
    (nn : ∀ᵐ w ∂P, ∀ t, 0 ≤ ratio X Y l t w)
    (one : ∀ᵐ w ∂P, ratio X Y l 0 w = 1)
    (iM : ∀ t, Integrable (fun w => massDifference X Y w t) P)
    (hl : 0 < l) (hst : s ≤ t) (ht : t ≤ 2)
    {A B : Ω → ℝ} {L : ℝ} (ma : Measurable[F t] A) (mb : Measurable[F s] B)
    (ba : ∀ w, ‖A w‖ ≤ M) (bb : ∀ w, ‖B w‖ ≤ L)
    (cond : P[fun w => massDifference X Y w t * A w | F s] ≤ᵐ[P]
      fun w => massDifference X Y w s * B w) :
    let Q := Bias.law P (ratio X Y l) 2
    IsProbabilityMeasure Q ∧ Q[A | F s] ≤ᵐ[Q] B := by
  intro Q
  have hQ : IsProbabilityMeasure Q := Bias.probability mart nn one 2
  have a : AEStronglyMeasurable A Q := (ma.mono (F.le t) le_rfl).aestronglyMeasurable
  have b' : AEStronglyMeasurable B Q := (mb.mono (F.le s) le_rfl).aestronglyMeasurable
  have ia : Integrable (fun w => massDifference X Y w t * A w) P :=
    (iM t).mul_bdd (ma.mono (F.le t) le_rfl).aestronglyMeasurable (ae_of_all _ ba)
  have ib : Integrable (fun w => massDifference X Y w s * B w) P :=
    (iM s).mul_bdd (mb.mono (F.le s) le_rfl).aestronglyMeasurable (ae_of_all _ bb)
  refine ⟨hQ,Local18.Backward.cond_of_events (F.le s)
    (.of_bound a M (ae_of_all _ ba)) (.of_bound b' L (ae_of_all _ bb)) mb ?_⟩
  intro E hE
  have n := nn.mono fun _ hw => hw 2
  refine (likelihood_read mart n ht (F.mono hst _ hE) ma ba).trans_le ?_
  refine le_trans ?_ (le_of_eq (likelihood_read mart n (hst.trans ht) hE mb bb).symm)
  apply div_le_div_of_nonneg_right _ hl.le
  rw [← setIntegral_condExp (F.le s) ia hE]
  exact integral_mono_ae integrable_condExp.integrableOn ib.integrableOn
    (ae_restrict_of_ae cond)
end Events

def Biased (α γ p C : ℝ) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
    {σ₀ ν : State} {X Y : Paths.Process Ω} {u v : Paths.Field Ω},
    SchemePath d b.scheme γ (σ₀+ν) X u → SchemePath d b.scheme γ σ₀ Y v →
    0 < (ν.mass : ℝ) → ∀ s h : ℝ≥0, 0 < h → s+h ≤ 2 → ∀ y : ℝ,
      let Q := Bias.law P (ratio X Y ν.mass) 2
      IsProbabilityMeasure Q ∧
      Q[fun w => pay (powerIndex α γ) h y (Y (s+h) w) | F s] ≤ᵐ[Q]
        fun w => C * (1+level (powerIndex α γ) h y (Y s w))^(-p)

set_option maxHeartbeats 1300000 in
theorem biased_of_laplace {α γ p C : ℝ} (h : RootAux.Admissible α γ)
    (order : OrderOne.{v} α γ) (hp : 0 < p) (hC : 0 < C) (lap : Laplace.{v} α γ p C) :
    Biased.{v} α γ p C := by
  intro Ω m P hP F hF hR d b σ₀ ν X Y u v x z hl s T hT h2 y
  let k := powerIndex α γ
  let l : ℝ := ν.mass
  have dx := weak_data (d:=d) (b:=b.scheme) x
  have dz := weak_data (d:=d) (b:=b.scheme) z
  have ho := Strong.pathwise_order (d:=d) (b:=b) z x (lower_le σ₀ ν)
  have nn := ratio_nonneg ho hl
  have one : ∀ᵐ w ∂P, ratio X Y l 0 w = 1 := by
    filter_upwards [dx.initial,dz.initial] with w hw hw'
    rw [ratio,massDifference,hw,hw',mass_increment,div_self hl.ne']
  have M := gap_martingale (d:=d) (b:=b) x z
  have mart : Martingale (ratio X Y l) F P := by
    have e : ratio X Y l = l⁻¹ • (fun t w => massDifference X Y w t) := by
      funext t w
      simp only [ratio,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
    rw [e]
    exact M.smul _
  obtain ⟨E,mE,ρ,hρ,f,R,N,r⟩ := readers d b h s
  let _ : MeasurableSpace E := mE
  have _ : IsProbabilityMeasure ρ := hρ
  have cost_le := cond_gap order lap r x z (lower_le σ₀ ν) hT y
  exact bias_of_cond_gap mart nn one M.integrable hl le_self_add h2
    ((pay_meas k T y).comp (dz.adapted (s+T)))
    ((bound_meas C p k hT y).comp (dz.adapted s))
    (fun w => pay_norm k T y (Y (s+T) w))
    (fun w => bound_norm hC hp k T y (Y s w)) cost_le

/-- Pending exactly the deterministic-start g = 1 part of L34. The
constant precedes the entire ambient, driver, pair, cut, lag and center. -/
theorem biased_terminal_interval_laplace {α γ : ℝ} (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1/α ≤ γ) (hg' : γ < 1) (order : OrderOne.{v} α γ) (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ Biased.{v} α γ p C := by
  obtain ⟨C,hC,lap⟩ := ordinary_laplace.{v} ha ha' hg hg' hp
  exact ⟨C,hC,biased_of_laplace ⟨ha,ha',hg,hg'⟩ order hp hC lap⟩

end Unified.TerminalInterval
