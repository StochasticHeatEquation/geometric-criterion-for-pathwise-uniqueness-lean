import Unified.CoupleCoefficients

/-! Full weak equations with a general coefficient. The regularized
case uses shifted A ξ γ. The power case is definitionally the same
integrand as in the original two equations. -/
universe v
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple

variable {Ω : Type v} {Δ : Type*} {H N U : MeasurableSpace Ω} [m : MeasurableSpace Ω] [d : MeasurableSpace Δ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Δ} [IsProbabilityMeasure Q]
    {X Y : Δ → Ω}

open SheTheorem Stable
variable {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {W : WhiteNoise P F} {D : MarkedPRM a P F}
    {γ : ℝ} {μ : FiniteMeasure ℝ} {Z : Paths.Process Ω} {u : Paths.Field Ω}

open Gaussian

structure WhiteEquation (W : WhiteNoise P F) (b : ℝ → ℝ → ℝ) (μ : FiniteMeasure ℝ)
    (Z : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  paths : Paths.PathData P F 2 μ Z u
  equation : ∀ f, IsTest f → ∃ (hp : PredictableField F (testField b u f))
      (hl : LocallySquareIntegrable P (testField b u f)),
    Shift.Dynamics P (fun _ => μ) Z f (fun t ω => Real.sqrt 2 * localIntegral W hp hl t ω)

structure JumpEquation (D : MarkedPRM a P F) (b : ℝ → ℝ → ℝ) (μ : FiniteMeasure ℝ)
    (Z : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  paths : Paths.PathData P F a.val μ Z u
  equation : ∀ f, IsTest f → ∃ I, Compensated D (markTest b u f) I ∧
    Shift.Dynamics P (fun _ => μ) Z f I

def powerCoeff (γ : ℝ) (_y r : ℝ) := r ^ γ

theorem white_power :
    Gaussian.Solution W γ μ Z u ↔
    (1 / (2:ℝ) ≤ γ ∧ γ < 1) ∧ μ ≠ 0 ∧ WhiteEquation W (powerCoeff γ) μ Z u := by
  constructor
  · intro h
    refine ⟨h.admissible,h.nonzero,h.paths,fun f hf => ?_⟩
    obtain ⟨hi,hl,he⟩ := h.equation f hf
    exact ⟨predictable_integrand h.paths.predictable γ
      (hf.1.continuous.measurable.comp measurable_snd),hl,he.mono fun _ hw => ⟨hi,hw⟩⟩
  rintro ⟨ha,hn,h⟩
  refine ⟨ha,hn,h.paths,fun f hf => ?_⟩
  obtain ⟨hp,hl,he⟩ := h.equation f hf
  exact ⟨he.exists.choose_spec.1,hl,he.mono fun _ hw => hw.2⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem jump_power :
    LocalSolution D γ μ Z u ↔
    (1 / a.val ≤ γ ∧ γ < 1) ∧ μ ≠ 0 ∧ JumpEquation D (powerCoeff γ) μ Z u := by
  constructor
  · intro h
    refine ⟨h.admissible,h.nonzero,h.paths,fun f hf => ?_⟩
    obtain ⟨hi,I,hI,he⟩ := h.equation f hf
    exact ⟨I,hI,he.mono fun _ hw => ⟨hi,hw⟩⟩
  rintro ⟨ha,hn,h⟩
  refine ⟨ha,hn,h.paths,fun f hf => ?_⟩
  obtain ⟨I,hI,he⟩ := h.equation f hf
  exact ⟨he.exists.choose_spec.1,I,hI,he.mono fun _ hw => hw.2⟩

variable {G : Filtration ℝ≥0 d} [G.IsComplete Q] [G.IsRightContinuous]
    {V : WhiteNoise Q G} {E : MarkedPRM a Q G} {b : ℝ → ℝ → ℝ}

theorem WhiteEquation.pull (h : WhiteEquation W b μ Z u) (hx : MeasurePreserving X Q P)
    (ha : ∀ t, @Measurable Δ Ω (G t) (F t) X)
    (he : ∀ A, (fun z => W.value A (X z)) =ᵐ[Q] V.value A) :
    WhiteEquation V b μ (fun t z => Z t (X z)) (fun t z => u t (X z)) := by
  refine ⟨pathData_lift hx ha h.paths,fun f hf => ?_⟩
  obtain ⟨hp,hl,hd⟩ := h.equation f hf
  exact ⟨white_pred ha hp,dynamic_pull hx ha he hp hl hd (white_pred ha hp) rfl⟩

omit [F.IsRightContinuous] in
theorem JumpEquation.pull (h : JumpEquation D b μ Z u) (hx : MeasurePreserving X Q P)
    (ha : ∀ t, @Measurable Δ Ω (G t) (F t) X)
    (he : ∀ A, (fun z => D.count A (X z)) =ᵐ[Q] E.count A) :
    JumpEquation E b μ (fun t z => Z t (X z)) (fun t z => u t (X z)) := by
  refine ⟨pathData_lift hx ha h.paths,fun f hf => ?_⟩
  obtain ⟨I,hI,hd⟩ := h.equation f hf
  exact ⟨fun t z => I t (X z),compensated_lift hx ha he hI,hx.quasiMeasurePreserving.ae hd⟩

end Unified.Couple
