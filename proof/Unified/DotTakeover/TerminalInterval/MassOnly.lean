import Unified.DotTakeover.TerminalInterval.ViaL34

/-! Exact reduction for this terminal estimate.  It suffices to establish
one fixed-time inequality per deterministic pair on the same input, for
the total mass and continuous decreasing tests of the lower state. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open Unified.Local16
open Unified.Laplace30.DualOrder (ContinuousPairs downTest laplace_order_borel)
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.TerminalInterval
universe v
attribute [local instance] Theory15.stateBorel

def RealizedMass (α γ : ℝ) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    (d : ClockRoot.Driver P F α) (b : Strong.Fixed α) (μ ν : State) (T : ℝ≥0),
    0 < T → ∃ (X Y : Paths.Process Ω) (u v : Paths.Field Ω),
      SchemePath d b.scheme γ (μ+ν) X u ∧ SchemePath d b.scheme γ μ Y v ∧
      ∀ ψ : State →ᵇ ℝ, (∀ η, 0 ≤ ψ η) → downTest ψ →
        (∫ w, massDifference X Y w T * ψ (Y T w) ∂P) ≤
          (ν.mass:ℝ) * ∫ w, ψ (Y T w) ∂P

theorem order_one_of_mass {α γ : ℝ} (h : RealizedMass.{v} α γ) :
    OrderOne.{v} α γ := by
  intro Ω m P p F c r d b μ ν X Y u v hx hy ho T ht ψ mψ nψ bψ dψ
  obtain ⟨A,B,f,g,ha,hb,hc⟩ := h d b μ ν T ht
  have ex := Strong.pathwise_unique (d:=d) (b:=b) hx ha
  have ey := Strong.pathwise_unique (d:=d) (b:=b) hy hb
  have mx := ((weak_data (d:=d) (b:=b.scheme) hx).adapted T).mono (F.le _) le_rfl
  have my := ((weak_data (d:=d) (b:=b.scheme) hy).adapted T).mono (F.le _) le_rfl
  have mg : Measurable (fun w => massDifference X Y w T) :=
    (mass_meas.comp mx).sub (mass_meas.comp my)
  have ng : 0 ≤ᵐ[P] (fun w => massDifference X Y w T) := by
    filter_upwards [ratio_nonneg ho zero_lt_one] with w hw
    change 0 ≤ massDifference X Y w T
    simpa only [ratio,div_one] using hw T
  have ig := (gap_martingale (d:=d) (b:=b) hx hy).integrable T
  refine laplace_order_borel my mg ng ig (NNReal.coe_nonneg ν.mass) ?_ ψ mψ nψ bψ dψ
  rintro k ck nk ⟨L,bk⟩ dk
  let φ : State →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup k ck L
    (fun η => (Real.norm_of_nonneg (nk η)).le.trans (bk η))
  refine le_trans (le_of_eq (integral_congr_ae ?_)) ((hc φ nk dk).trans_eq ?_)
  · filter_upwards [ex,ey] with w h l
    simp only [massDifference,h.1 T,l.1 T]
    rfl
  · apply congrArg (fun s : ℝ => (ν.mass:ℝ) * s)
    apply integral_congr_ae
    filter_upwards [ey] with w l
    rw [l.1 T]
    rfl

theorem mass_iff_order_one {α γ : ℝ} (a : RootAux.Admissible α γ) :
    RealizedMass.{v} α γ ↔ OrderOne.{v} α γ := by
  refine ⟨order_one_of_mass,?_⟩
  intro h Ω m P p F c r d b μ ν T ht
  obtain ⟨U,hu⟩ := Laplace30.DualOrder.physical_exists d b a
  obtain ⟨u,hx⟩ := hu (μ+ν)
  obtain ⟨v,hy⟩ := hu μ
  refine ⟨_,_,u,v,hx,hy,?_⟩
  intro ψ nψ dψ
  exact h (d:=d) (b:=b) hx hy (hu.ordered (lower_le μ ν)) T ht ψ
    ψ.continuous.measurable nψ ⟨‖ψ‖,fun η => (le_abs_self _).trans (ψ.norm_coe_le_norm η)⟩ dψ

theorem mass_of_pairs {α γ : ℝ} (a : RootAux.Admissible α γ)
    (h : ContinuousPairs.{v} α γ) : RealizedMass.{v} α γ :=
  (mass_iff_order_one a).2 (order_one_via_L34 a h)

theorem uniform_via_mass {α γ : ℝ} (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1/α ≤ γ) (hg' : γ < 1) (h : RealizedMass.{v} α γ) :
    ∃ R : ℝ → ℝ, ∀ p : ℝ, 0 < p → 0 < R p ∧ Biased.{v} α γ p (R p) :=
  uniform_p ha ha' hg hg' (order_one_of_mass h)

end Unified.TerminalInterval
