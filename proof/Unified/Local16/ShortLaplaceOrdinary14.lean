import Unified.Local16.HitOscillationSequence14
import Unified.Local16.StrongSharedKernel
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace SHEG14.FirstHit
open Unified Unified.Stable Unified.Local16 Unified.Local16.Strong Unified.Local16.Window05
open G23.JointLaw (Regular WhiteLaw MarkedLaw Joint WhiteData MarkedData law path path_meas path_agrees whiteRecord white_meas)
open Group17.StableArray (fullArray fullArray_meas_filtered)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : State} {α γ : ℝ}
    {L : ClockRoot.Driver P F α} {B : Local16.Strong.Fixed α}
    {E : Type} [MeasurableSpace E]

theorem marginalTerminal_eq_map {A : Ω → E} (hA : Measurable A)
    (data : Paths.WeakData P F α μ X u) {Q : State → ProbabilityMeasure (Joint E)}
    (hQ : law P μ X A = Q μ) (t : ℝ≥0) :
    marginalTerminal Q t μ = P.map (X t) := by
  unfold marginalTerminal
  rw [← hQ]
  change (P.map (fun ω => (path μ X ω,A ω))).map (fun z : Joint E => z.1.val t) = _
  have hm : Measurable (fun z : Joint E => z.1.val t) :=
    ((measurable_pi_apply t).comp measurable_subtypeVal).comp measurable_fst
  rw [Measure.map_map hm ((path_meas data).prodMk hA)]
  apply Measure.map_congr
  filter_upwards [path_agrees data] with ω hw
  exact hw t

theorem stateLaplace_L27_payoff (g : PaperGrid) (x R : ℝ) (μ : State) :
    stateLaplace (outerBall x R g.q) (g.η^2) μ =
      Unified.Laplace30.payoff (Unified.Hit27.test x R g.q g.bStar) μ := by
  have hr : (3/4:ℝ)*R*Real.sqrt (g.q:ℝ) = 3*R*Real.sqrt (g.q:ℝ)/4 := by ring
  rw [Unified.Laplace30.payoff,Unified.Hit27.test_value,hr,←paperGrid_eta_eq]
  unfold stateLaplace outerBall Measure.real
  rw [neg_div]

theorem marginalF_L27_value (Q : State → ProbabilityMeasure (Joint E))
    (K : ℝ≥0 → Unified.Laplace30.Terminal)
    (hmap : ∀ t μ, marginalTerminal Q t μ = K t μ)
    (g : PaperGrid) (x R : ℝ) (t : ℝ≥0) (μ : State) :
    marginalF Q t (g.η^2) (outerBall x R g.q) μ =
      Unified.Laplace30.value (K t) (Unified.Hit27.test x R g.q g.bStar) μ := by
  unfold marginalF Unified.Laplace30.value
  rw [hmap]
  exact integral_congr_ae (ae_of_all _ (stateLaplace_L27_payoff g x R))

theorem short_grid_from_L27_ordinary {sol : Family E}
    (Q : State → ProbabilityMeasure (Joint E)) (hQ : ∀ μ, sol μ (Q μ))
    (K : ℝ≥0 → Unified.Laplace30.Terminal)
    (hmap : ∀ t μ, marginalTerminal Q t μ = K t μ)
    (g : PaperGrid) (x R C err a : ℝ)
    (hShort : ∀ i : Fin (g.J a),
      Unified.Hit27.ShortError (K (g.T-g.v a i)) (Unified.Hit27.test x R g.q g.bStar)
        ((g.T-g.v a i:ℝ≥0):ℝ) a C err) :
    ShortLaplaceGrid sol (g.v a) g.T (outerBall x R g.q) (g.η^2) C err a := by
  apply short_grid_from_marginal Q hQ Metric.isOpen_ball.measurableSet
  intro i l inc
  change marginalF Q (g.T-g.v a i) (g.η^2) (outerBall x R g.q) l -
    marginalF Q (g.T-g.v a i) (g.η^2) (outerBall x R g.q) (l+inc) ≤
      marginalF Q (g.T-g.v a i) (g.η^2) (outerBall x R g.q) l *
        (C * (((g.T-g.v a i:ℝ≥0):ℝ)^(-a)) * inc.toMeasure.real univ+err)
  rw [marginalF_L27_value Q K hmap g x R,marginalF_L27_value Q K hmap g x R]
  exact hShort i l inc

/-- Convert the ordinary L27/L30 realized terminal kernel to the literal B106
joint-law short-Laplace grid, with the identical test, exponent, durations,
uniform additive error and all finite nonnegative start states. -/
theorem fixed_short_grid_from_ordinary (hg : RootAux.Admissible α γ)
    (K : ℝ≥0 → Unified.Laplace30.Terminal) (hK : Unified.Hit27.Realized L B γ K)
    (g : PaperGrid) (x R C err : ℝ)
    (hShort : ∀ i : Fin (g.J (massPower α γ)),
      Unified.Hit27.ShortError (K (g.T-g.v (massPower α γ) i))
        (Unified.Hit27.test x R g.q g.bStar) ((g.T-g.v (massPower α γ) i:ℝ≥0):ℝ)
        (massPower α γ) C err) :
    FixedShortGrid L B γ g x R C err := by
  cases L with
  | white W =>
    obtain ⟨Q,_,hQ,ρ,hρ,K₀,hK₀,f,hf,_,_,_,hActual⟩ :=
      white_shared_kernel B.regular hg
    have hmap (t : ℝ≥0) (μ : State) : marginalTerminal Q t μ = K t μ := by
      obtain ⟨X,z,hX,hmap⟩ := hK μ
      have hX' : SHEClosed.Actual.Tight.Series.WhitePath W B.regular.val γ μ X z := hX
      rw [marginalTerminal_eq_map (white_meas W) hX'.data (hActual W hX').1 t,hmap]
    exact short_grid_from_L27_ordinary Q hQ K hmap g x R C err _ hShort
  | @marked a W =>
    obtain ⟨Q,_,hQ,ρ,hρ,K₀,hK₀,f,hf,_,_,_,hActual⟩ :=
      marked_shared_kernel a B.regular hg
    have hmap (t : ℝ≥0) (μ : State) : marginalTerminal Q t μ = K t μ := by
      obtain ⟨X,z,hX,hmap⟩ := hK μ
      have hX' : SHEClosed.Actual.Tight.Series.MarkedPath W B.regular.val γ μ X z := hX
      rw [marginalTerminal_eq_map (fullArray_meas_filtered W .all) hX'.data (hActual W hX').1 t,hmap]
    exact short_grid_from_L27_ordinary Q hQ K hmap g x R C err _ hShort

#print axioms marginalTerminal_eq_map
#print axioms stateLaplace_L27_payoff
#print axioms marginalF_L27_value
#print axioms short_grid_from_L27_ordinary
#print axioms fixed_short_grid_from_ordinary
end SHEG14.FirstHit
