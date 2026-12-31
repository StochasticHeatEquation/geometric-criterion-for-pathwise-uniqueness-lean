import StateTransition

/- The deterministic solutions have a nonzero-start clause. The random-start
evolution admits the identically zero path on the given original driver. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Stable
  SHEClosed.Actual SHEClosed.Joint
open scoped Topology NNReal ENNReal
namespace CriticalGeometry
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}

theorem emptyPaths (P : Measure Ω) (F : Filtration ℝ≥0 m) (α : ℝ) :
    Shift.RandomPaths P F α 0 0 0 ∧ Shift.Fixed (0 : Paths.Process Ω) P := by
  have d : Paths.densityMeasure 0 = 0 := by
    simp [Paths.densityMeasure]
  refine ⟨⟨fun _ => measurable_const,ae_of_all _ fun _ => rfl,
    ae_of_all _ fun _ => IsCadlag.const,fun _ => ae_of_all _ fun _ => continuous_const,
    measurable_const,?_⟩,?_⟩
  · apply ae_of_all
    intro p
    change FiniteMeasure.toMeasure (Function.leftLim (fun _ : ℝ≥0 => (0:FM)) _) =
      Paths.densityMeasure 0
    rw [(continuousWithinAt_const).leftLim_eq,d]
    rfl
  · exact fun _ _ => ⟨fun _ => 0,fun _ => measurable_const,
      ae_of_all _ fun _ => ⟨continuous_const,d.symm⟩⟩

theorem emptyDynamics (f : ℝ → ℝ) {I : ℝ≥0 → Ω → ℝ}
    (h : ∀ᵐ w ∂P, ∀ t, I t w = 0) : Shift.Dynamics P 0 0 f I := by
  filter_upwards [h] with w hw
  have hz : Gaussian.drift (0 : Paths.Process Ω) f w = 0 := by ext; simp [Gaussian.drift,Gaussian.pair]
  simp [hz,Gaussian.pair,hw]
  exact fun _ => (integrable_zero _ _ _).integrableOn

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {γ q : ℝ} {a : Index} {W : WhiteNoise P F} {D : MarkedPRM a P F}
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem emptyLocalIntegral (W : WhiteNoise P F) {H : ℝ≥0 → Ω → ℝ → ℝ}
    (hp : PredictableField F H) (e : H = 0) :
    ∃ hl : LocallySquareIntegrable P H,
      ∀ᵐ w ∂P, ∀ t, localIntegral W hp hl t w = 0 := by
  subst H
  have hl : LocallySquareIntegrable P (0 : ℝ≥0 → Ω → ℝ → ℝ) := by
    intro t
    simp [pathEnergy,spatialEnergy]
  have hf : MemLp (zeroExtendField (0 : ℝ≥0 → Ω → ℝ → ℝ)) 2 (volume.prod (P.prod volume)) := by
    simp [show zeroExtendField (0 : ℝ≥0 → Ω → ℝ → ℝ) = 0 by ext; simp [zeroExtendField]]
  refine ⟨hl,localIntegral_eq_continuous_version W hp hl hf (X:=0) (fun _ => continuous_const) ?_⟩
  intro t
  have z : integralUpTo W hp hf t = 0 := by
    unfold integralUpTo predictableIntegral
    rw [← map_zero (closureIntegral W)]
    apply congrArg (closureIntegral W)
    apply Subtype.ext
    change (timeWindow_memLp hf 0 t).toLp _ = 0
    have he : zeroExtendField (timeWindow 0 t (0 : ℝ≥0 → Ω → ℝ → ℝ)) = 0 := by
      ext
      simp [zeroExtendField,timeWindow]
    simp [he]
  rw [z]
  exact (Lp.coeFn_zero ℝ 2 P).symm

theorem whiteStateZero (W : WhiteNoise P F) (g : 1/2 ≤ γ ∧ γ < 1) (t : ℝ≥0) :
    Shift.whiteKernel.{v} g t 0 = Measure.dirac 0 := by
  obtain ⟨p,r⟩ := emptyPaths P F 2
  have s : Shift.WhiteStart W γ 0 0 0 := by
    refine ⟨⟨g,p,?_⟩,r⟩
    intro f hf H hp
    have e : H = 0 := by
      ext
      simp [H,Gaussian.integrand,Real.zero_rpow (show γ ≠ 0 by linarith [g.1])]
    obtain ⟨l,h⟩ := emptyLocalIntegral W hp e
    exact ⟨l,emptyDynamics f (h.mono fun w hw t => by rw [hw,mul_zero])⟩
  rw [← Shift.white_from_state (μ:=0) s]
  change P.map (fun _ => (0:FM)) = _
  simp

theorem jumpStateZero (D : MarkedPRM a P F) (g : 1/a.val ≤ γ ∧ γ < 1) (t : ℝ≥0) :
    Shift.jumpKernel.{v} (b:=a) g t 0 = Measure.dirac 0 := by
  obtain ⟨p,r⟩ := emptyPaths P F a.val
  have s : Shift.JumpStart D γ 0 0 0 := by
    refine ⟨⟨g,p,?_⟩,r⟩
    intro f _
    refine ⟨0,?_,emptyDynamics f (ae_of_all _ fun _ _ => rfl)⟩
    have hg := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le g.1
    have e : (fun z : Ω × Point => markField γ 0 f z.1 z.2) = 0 := by
      ext
      simp [markField,Real.zero_rpow hg.ne']
    rw [e]
    exact Compensated.zero D
  rw [← Shift.jump_from_state (μ:=0) s]
  change P.map (fun _ => (0:FM)) = _
  simp

theorem resolvedWhitePower (sol : Gaussian.Solution W γ μ X u) (hq : 1 ≤ q)
    (ex : whiteExistence.{v} γ) :
    backwardPower P F X (scaling 2 γ) q (powerFactor (scaling 2 γ) q (whiteBound γ q)) := by
  apply gaussianBackwardPower sol hq
  exact fun t _ => ⟨_,inferInstance,Shift.white_marginal sol.admissible t Ω,
    whiteResolvedOutput _ ex t (whiteStateZero W sol.admissible t)⟩

theorem resolvedJumpPower (sol : LocalSolution D γ μ X u) (hq : 1 ≤ q) (hlt : q < a.val)
    (ex : jumpExistence.{v} a γ) :
    backwardPower P F X (scaling a.val γ) q (powerFactor (scaling a.val γ) q (jumpBound a γ q)) := by
  apply stableBackwardPower sol hq hlt
  exact fun t _ => ⟨_,inferInstance,Shift.jump_marginal (b:=a) sol.admissible t Ω,
    jumpResolvedOutput _ ex t (jumpStateZero D sol.admissible t)⟩

end CriticalGeometry
