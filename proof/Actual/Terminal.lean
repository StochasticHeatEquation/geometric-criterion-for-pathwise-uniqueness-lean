import Actual.Profile

open MeasureTheory Set Filter SheTheorem Unified Unified.Mild SHEClosed.Joint
  SHEClosed.Conditional SHEClosed.Weighted
open scoped ENNReal NNReal Topology
noncomputable section
namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    {γ : ℝ} {T : ℝ≥0}

theorem gaussian_terminal (h : Gaussian.WeakSolution W γ μ X u) (ht : 0 < T) :
    Measurable[(borel ℝ).prod (F T)] (Function.uncurry (profile X ht)) ∧
    ∀ x, TerminalResult P X μ ht x (scaling 2 γ) γ (Ici 1) (whiteBound γ) ∧
      ∃ (hp : PredictableField F (probe u γ T x T))
        (hi : LocallySquareIntegrable P (probe u γ T x T)),
        ∀ᵐ ω ∂P, (profile X ht x ω : ℝ) = HeatStart.evolve μ T x +
          Real.sqrt 2 * localIntegral W hp hi T ω := by
  refine ⟨profile_measurable h.paths.adapted ht,fun x => ?_⟩
  obtain ⟨M,j,hp,hi,he⟩ := gaussian_trace h ht x
  have hc := terminal_clock h.paths (by norm_num) le_rfl h.admissible.1 h.admissible.2
    (whiteC_ne _) (weak_gaussian_mass h) (weak_gaussian_strips h le_rfl) ht x
  have hm := white_mean (M:=M) hp hi hc (he.mono fun _ hw => hw T)
  refine ⟨j.result ht h.paths hm (fun _ hq => gaussian_smoothed h hq),hp,hi,?_⟩
  filter_upwards [j.profile_ae ht,he] with ω hv hw
  rw [hv,endpoint,hw]

theorem stable_terminal (h : Stable.LocalWeakSolution D γ μ X u) (ht : 0 < T) :
    Measurable[(borel ℝ).prod (F T)] (Function.uncurry (profile X ht)) ∧
    ∀ x, TerminalResult P X μ ht x (scaling α.val γ) γ (Ico 1 α.val) (jumpBound α γ) ∧
      ∃ M, Stable.Compensated D (Stable.timeMarkField γ u (terminal T x)) M ∧
        ∀ᵐ ω ∂P, (profile X ht x ω : ℝ) = HeatStart.evolve μ T x + M T ω := by
  refine ⟨profile_measurable h.paths.adapted ht,fun x => ?_⟩
  obtain ⟨M,j,hi⟩ := stable_trace h ht x
  have hc := terminal_clock h.paths α.property.1 α.property.2.le h.admissible.1 h.admissible.2
    (jumpC_ne _ _) (weak_stable_mass h) (weak_stable_strips h) ht x
  have hp : Tail.Pred F (probe u γ T x T) :=
    Gaussian.predictable_integrand h.paths.predictable γ (terminal_meas T x)
  have he := probe_mark u γ T x T
  simp only [Real.inner_apply,one_mul] at he
  have hm := jump_mean (D:=D) (M:=M) hp hc (by rw [he]; exact hi) j.adapted.measurable
  exact ⟨j.result ht h.paths hm (fun _ hq => stable_smoothed h hq.1 hq.2),M,hi,j.profile_ae ht⟩

end SHEClosed.Actual
