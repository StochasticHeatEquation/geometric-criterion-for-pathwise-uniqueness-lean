import Unified.Laplace30.CoarseBridge

/-! Only the half-height instance of bridge descent is used here.
The real infimum is taken over the closed interval, with the jointly
measurable terminal density used at the endpoint. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse

universe u
set_option maxHeartbeats 1600000
variable {α γ L b : ℝ} {T : ℝ≥0} {r : Regularization α}
    {P : Terminal} {f : ℝ → ℝ}


def bridgeValue {Ω : Type u} (T : ℝ≥0) (X : Paths.Process Ω) (g : Ω → ℝ → ℝ)
    (ω : Ω) (x : ℝ) (s : Icc 0 T) : ℝ :=
  if s.val = T then g ω x else HeatStart.evolve (X s.val ω) (↑(T-s.val) : ℝ) x

def BridgeDescent (r : Regularization α) (γ : ℝ) (T : ℝ≥0) (c C : ℝ) : Prop :=
  ∀ (Ω : Type u) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (F : Filtration ℝ≥0 m) [F.IsComplete Q] [F.IsRightContinuous]
    (D : ClockRoot.Driver Q F α) (μ : State) (X : Paths.Process Ω) (a : Paths.Field Ω),
    SchemePath D r.scheme γ μ X a →
    ∃ g : Ω → ℝ → ℝ, Measurable[(F T).prod inferInstance] (Function.uncurry g) ∧
      (∀ᵐ ω ∂Q, (∀ᵐ x, 0 ≤ g ω x) ∧ (X T ω).toMeasure =
        volume.withDensity (fun x => ENNReal.ofReal (g ω x))) ∧
      ∀ x, Q.real {ω | iInf (bridgeValue T X g ω x) ≤ HeatStart.evolve μ T x / 2} ≤
        C * exp (-(c * (HeatStart.evolve μ T x / (T:ℝ)^(powerIndex α γ))^(1-γ)))

theorem BridgeDescent.half {c C : ℝ} (h : BridgeDescent.{u} r γ T c C) :
    BridgeHalf.{u} r γ T c C := by
  intro Ω m Q ip F iF jF D μ X a hx
  obtain ⟨g,hg,he,hd⟩ := h Ω Q F D μ X a hx
  have mg : Measurable (Function.uncurry g) :=
    hg.mono (MeasurableSpace.prod_mono (F.le T) le_rfl) le_rfl
  refine ⟨g,mg,?_,?_⟩
  · filter_upwards [he] with ω hw
    have mw : Measurable (g ω) := mg.comp measurable_prodMk_left
    have hf := measure_lt_top (X T ω).toMeasure univ
    rw [hw.2,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hf
    refine ⟨⟨mw.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hw.1).mpr hf⟩,hw.1,?_⟩
    intro J mj
    rw [Measure.real,hw.2,withDensity_apply _ mj,
      integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hw.1)
        mw.aestronglyMeasurable]
  · refine ae_of_all _ fun x => (measureReal_mono ?_).trans (hd x)
    intro ω hw
    let i : Icc 0 T := ⟨T,bot_le,le_rfl⟩
    have heq : bridgeValue T X g ω x i = g ω x := ite_eq_left rfl
    have hb : BddBelow (Set.range (bridgeValue T X g ω x)) := by
      refine ⟨min 0 (g ω x),?_⟩
      rintro _ ⟨s,rfl⟩
      unfold bridgeValue
      split
      · exact min_le_right _ _
      · refine (min_le_left _ _).trans ?_
        unfold HeatStart.evolve
        exact integral_nonneg (fun y => heatKernel_nonneg _ _)
    exact (ciInf_le hb i).trans (heq.le.trans (le_of_lt hw))

end Unified.Laplace30.Coarse
