import Unified.Laplace30.PairCost
import Unified.Local16.RegBoundsActual
import Unified.Local16.MassBias
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The genuine weak SchemePath, including both drivers. A probability
law of the mass bias at two and its reductions to earlier events are
deduced, without assuming any change-of-measure identities at the cut. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open Unified.Local16 Unified.Local18.Focus
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30

local instance : BorelSpace State := Theory15.stateBorel

structure Regularization (α : ℝ) where
  ξ : ℝ
  positive : 0 < ξ
  D : Set ℝ
  interval : OrdConnected D
  bounded : α < 2 → Bornology.IsBounded D
  full : α = 2 → D = univ

def Regularization.scheme {α : ℝ} (r : Regularization α) : Scheme α :=
  .regularized r.ξ r.positive r.D r.interval r.bounded r.full

variable {α γ d : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous]
    {L : ClockRoot.Driver P F α} {c : Scheme α}
    {X Y : Paths.Process Ω} {u w : Paths.Field Ω} {μ ν : State}

theorem scheme_data (h : SchemePath L c γ μ X u) : Paths.WeakData P F α μ X u := by
  cases L with
  | white W =>
    change WhitePath W c γ μ X u at h
    exact h.data
  | @marked a D =>
    change MarkedPath D c γ μ X u at h
    exact h.data

theorem scheme_heat (h : SchemePath L c γ μ X u) :
    RegularizedBounds.Heat P F μ X u :=
  (regularized_bounds h (le_refl μ.mass)).1.heat

theorem scheme_ratio (hx : SchemePath L c γ (μ+ν) X u) (hy : SchemePath L c γ μ Y w)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω).toMeasure ≤ (X t ω).toMeasure)
    (hd : 0 < mass ν) :
    Martingale (ratio X Y (mass ν)) F P ∧
    (∀ᵐ ω ∂P, ∀ t, 0 ≤ ratio X Y (mass ν) t ω) ∧
    (∀ᵐ ω ∂P, ratio X Y (mass ν) 0 ω = 1) ∧
    IsProbabilityMeasure (Bias.law P (ratio X Y (mass ν)) 2) := by
  have hm : Martingale (ratio X Y (mass ν)) F P := by
    have e : ratio X Y (mass ν) =
        (mass ν)⁻¹ • (RegularizedBounds.mass X - RegularizedBounds.mass Y) := by
      funext t ω
      simp only [ratio, massDifference, RegularizedBounds.mass, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul, div_eq_inv_mul]
    rw [e]
    exact ((scheme_heat hx).martingale.sub (scheme_heat hy).martingale).smul _
  have hn := Local16.ratio_nonneg ho hd
  have h0 : ∀ᵐ ω ∂P, ratio X Y (mass ν) 0 ω = 1 := by
    filter_upwards [(scheme_data hx).initial,(scheme_data hy).initial] with ω ex ey
    rw [ratio,massDifference,ex,ey,← mass_eq,← mass_eq]
    have e : mass (μ + ν) = mass μ + mass ν := by
      unfold mass
      rw [FiniteMeasure.toMeasure_add,measureReal_add_apply]
    rw [e,add_sub_cancel_left,div_self hd.ne']
  exact ⟨hm,hn,h0,Bias.probability hm hn h0 2⟩

/-- Test the fixed horizon likelihood at any earlier time t. -/
theorem bias_read_at {Z : ℝ≥0 → Ω → ℝ} (hm : Martingale Z F P)
    (hn : ∀ᵐ ω ∂P, ∀ i, 0 ≤ Z i ω)
    {t H : ℝ≥0} (ht : t ≤ H) {f : Ω → ℝ} {B : ℝ}
    (mf : Measurable[F t] f) (bf : ∀ ω, ‖f ω‖ ≤ B)
    {A : Set Ω} (hA : MeasurableSet[F t] A) :
    (∫ ω in A, f ω ∂Bias.law P Z H) = ∫ ω in A, Z t ω * f ω ∂P := by
  have hz : Measurable (Z H) := ((hm.stronglyMeasurable H).measurable).mono (F.le H) le_rfl
  have hi : Integrable (Z H * f) P := (hm.integrable H).mul_bdd
    (mf.mono (F.le t) le_rfl).aestronglyMeasurable (ae_of_all _ bf)
  have hp := condExp_mul_of_stronglyMeasurable_right mf.stronglyMeasurable hi (hm.integrable H)
  have he : P[Z H * f | F t] =ᵐ[P] Z t * f :=
    hp.trans ((hm.condExp_ae_eq ht).mul (Filter.EventuallyEq.refl _ f))
  change (∫ ω in A, f ω ∂tilted P (Z H)) = _
  rw [tilted_event hz (hn.mono fun _ h => h H) (F.le t _ hA),
    ← setIntegral_condExp (F.le t) hi hA]
  exact integral_congr_ae (ae_restrict_of_ae he)

def atPair (X Y : Paths.Process Ω) (t : ℝ≥0) (ω : Ω) := (X t ω,Y t ω)

def pairingCost (d : ℝ) (f : ℝ → ℝ) (p : State × State) :=
  (mass p.1 - mass p.2) / d * payoff f p.2

theorem pairingCost_eq (X Y : Paths.Process Ω) (d : ℝ) (f : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :
    pairingCost d f (atPair X Y t ω) = ratio X Y d t ω * payoff f (Y t ω) := by
  simp only [pairingCost,atPair,ratio,massDifference,mass_eq]

/-- Raw ordinary-law event identity. No input about the expectation of
the payoff, the mass likelihood, or their product appears here. -/
def PairRestart (P : Measure Ω) (F : Filtration ℝ≥0 m) (X Y : Paths.Process Ω)
    (s h : ℝ≥0) (J : Kernel Ω (State × State)) : Prop :=
  ∀ A : Set Ω, MeasurableSet[F s] A →
    (P.restrict A).map (atPair X Y (s+h)) = J ∘ₘ (P.restrict A)

theorem restart_integral {s h : ℝ≥0} {J : Kernel Ω (State × State)} [IsMarkovKernel J]
    (hr : PairRestart P F X Y s h J)
    (mx : Measurable (X (s+h))) (my : Measurable (Y (s+h)))
    {g : State × State → ℝ} (mg : Measurable g)
    (hi : Integrable (fun ω => g (atPair X Y (s+h) ω)) P)
    {A : Set Ω} (ha : MeasurableSet[F s] A) :
    Integrable (fun ω => ∫ p, g p ∂J ω) (P.restrict A) ∧
    (∫ ω in A, g (atPair X Y (s+h) ω) ∂P) = ∫ ω in A, ∫ p, g p ∂J ω ∂P := by
  have mz : Measurable (atPair X Y (s+h)) := mx.prodMk my
  have i : Integrable g ((P.restrict A).map (atPair X Y (s+h))) :=
    (integrable_map_measure mg.aestronglyMeasurable mz.aemeasurable).mpr hi.integrableOn
  rw [hr A ha,Measure.comp_eq_comp_const_apply] at i
  refine ⟨?_,?_⟩
  · simpa only [Kernel.const_apply] using i.integral_comp
  · rw [← integral_map mz.aemeasurable mg.aestronglyMeasurable,hr A ha,
      Measure.comp_eq_comp_const_apply,Kernel.integral_comp i,Kernel.const_apply]

end Unified.Laplace30
