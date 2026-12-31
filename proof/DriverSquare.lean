import ShortSquare

/- Apply the short-ratio estimate to each actual driver and pass to the
corresponding canonical state kernel. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Stable
  SHEClosed.Actual SHEClosed.Joint TopologicalSpace
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

local notation "FM" => FiniteMeasure ℝ
universe v w
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω} {a δ : Index}
    {W : WhiteNoise P F} {B : MarkedPRM a P F}
    {h s γ C k : ℝ} {n : ℕ} {T : ℝ≥0} {Φ : FM → ℝ}

theorem whiteShortSquare (sol : Gaussian.Solution W γ μ X u) (ex : whiteExistence.{v} γ)
    (hn : (32:ℝ) ≤ (n:ℝ)*(1-γ)) (hh : 0 < h) (hs : s ∈ Icc (h/2) h)
    (he : s + (T:ℝ) = h) (x : ℝ) (mΦ : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) :
    let k := scaling 2 γ
    Integrable (fun w => Φ (focus s k x (X T w))^2) P ∧
    (∫ w, Φ (focus s k x (X T w))^2 ∂P) ≤
      squarePrice k (whiteBound γ 1) n * wide 128 (focus h k x μ)^2 :=
  shortSquare sol.paths.initial sol.paths.adapted (gaussianBackwardHeat sol.weakSolution)
    (whiteDevTransition sol ex) ENNReal.toReal_nonneg (by linarith [sol.admissible.1])
    (scalingPositive (by norm_num) le_rfl sol.admissible.2) hn hh hs he x
    (whiteHeatTrace sol.weakSolution (by linarith [hs.1]) _ _) mΦ dom

theorem jumpShortSquare (sol : LocalSolution B γ μ X u) (ex : jumpExistence.{v} a γ)
    (hn : (32:ℝ) ≤ (n:ℝ)*(1-γ)) (hh : 0 < h) (hs : s ∈ Icc (h/2) h)
    (he : s + (T:ℝ) = h) (x : ℝ) (mΦ : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) :
    let k := scaling a.val γ
    Integrable (fun w => Φ (focus s k x (X T w))^2) P ∧
    (∫ w, Φ (focus s k x (X T w))^2 ∂P) ≤
      squarePrice k (jumpBound a γ 1) n * wide 128 (focus h k x μ)^2 :=
  shortSquare sol.paths.initial sol.paths.adapted (stableBackwardHeat sol.weakSolution)
    (jumpDevTransition sol ex) ENNReal.toReal_nonneg
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans sol.admissible.1)
    (scalingPositive a.property.1 a.property.2.le sol.admissible.2) hn hh hs he x
    (jumpHeatTrace sol.weakSolution (by linarith [hs.1]) _ _) mΦ dom

theorem emptySquare (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (hc : 0 ≤ C) (hh : 0 < h) (k x : ℝ) (n : ℕ) :
    (∫ ν, Φ (focus (h/2) k x ν)^2 ∂Measure.dirac (0:FM)) ≤
      squarePrice k C n * wide 128 (focus h k x 0)^2 := by
  have mf : Measurable (fun ν => Φ (focus (h/2) k x ν)^2) :=
    (mΦ.comp (focusMeas _ _ _)).pow_const _
  have z := observableFourth dom (focus (h/2) k x 0)
  rw [focus,rawZoomMean _ k x (half_pos hh) (by norm_num : (0:ℝ) < 128)] at z
  simp only [HeatStart.evolve,FiniteMeasure.toMeasure_zero,integral_zero_measure,mul_zero] at z
  have e := eq_zero_of_pow_eq_zero (z.antisymm (by positivity))
  rw [integral_dirac' _ _ mf.stronglyMeasurable,focus,e,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
  unfold squarePrice inversePrice
  positivity

theorem whiteKernelSquare (W : WhiteNoise P F) (g : 1/2 ≤ γ ∧ γ < 1)
    (ex : whiteExistence.{v} γ) (hn : (32:ℝ) ≤ (n:ℝ)*(1-γ)) (hh : 0 < h)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) :
    kernelSquare (Shift.whiteKernel.{v} g (h/2).toNNReal) Φ (scaling 2 γ) h
      (squarePrice (scaling 2 γ) (whiteBound γ 1) n) := by
  intro ν x
  by_cases hν : ν = 0
  · rw [hν,whiteStateZero W]
    exact emptySquare mΦ dom ENNReal.toReal_nonneg hh _ _ _
  obtain ⟨S,mS,Q,pQ,G,r,c,D,Y,v,sol⟩ := ex ν hν
  have mf : Measurable (fun ξ => Φ (focus (h/2) (scaling 2 γ) x ξ)^2) :=
    (mΦ.comp (focusMeas _ _ _)).pow_const _
  rw [← Shift.white_from_state (Shift.white_start_iff.mp sol).2,
    integral_map sol.paths.adapted.measurable.aemeasurable mf.aestronglyMeasurable]
  exact (whiteShortSquare sol ex hn hh ⟨le_rfl,half_le_self hh.le⟩
    (by rw [Real.coe_toNNReal _ (by positivity)]; ring) x mΦ dom).2

theorem jumpKernelSquare (B : MarkedPRM a P F) (g : 1/a.val ≤ γ ∧ γ < 1)
    (ex : jumpExistence.{v} a γ) (hn : (32:ℝ) ≤ (n:ℝ)*(1-γ)) (hh : 0 < h)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) :
    kernelSquare (Shift.jumpKernel.{v} (b:=a) g (h/2).toNNReal) Φ (scaling a.val γ) h
      (squarePrice (scaling a.val γ) (jumpBound a γ 1) n) := by
  intro ν x
  by_cases hν : ν = 0
  · rw [hν,jumpStateZero B]
    exact emptySquare mΦ dom ENNReal.toReal_nonneg hh _ _ _
  obtain ⟨S,mS,Q,pQ,G,r,c,D,Y,v,sol⟩ := ex ν hν
  have mf : Measurable (fun ξ => Φ (focus (h/2) (scaling a.val γ) x ξ)^2) :=
    (mΦ.comp (focusMeas _ _ _)).pow_const _
  rw [← Shift.jump_from_state (Shift.jump_start_iff.mp sol).2,
    integral_map sol.paths.adapted.measurable.aemeasurable mf.aestronglyMeasurable]
  exact (jumpShortSquare sol ex hn hh ⟨le_rfl,half_le_self hh.le⟩
    (by rw [Real.coe_toNNReal _ (by positivity)]; ring) x mΦ dom).2

theorem whiteSpliceOfStages {t : ℝ} (sol : Gaussian.Solution W γ μ X u)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (ex : whiteExistence.{v} γ)
    (ap : ∀ h : ℝ, 0 < h → h ≤ t/2 →
      stageApproximation.{w} δ (fun _ => Limit.atomic δ) 2 γ (h/2).toNNReal
        (Shift.whiteKernel.{v} sol.admissible (h/2).toNNReal)) :
    spliceInput P F Φ X (scaling 2 γ) t := by
  obtain ⟨n,hn⟩ := enoughBands sol.admissible.2
  exact resolvedWhiteSplice sol mΦ dom ap fun _ hh _ =>
    whiteKernelSquare W sol.admissible ex hn hh mΦ dom

theorem jumpSpliceOfStages {t : ℝ} (sol : LocalSolution B γ μ X u)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (ex : jumpExistence.{v} a γ)
    (ap : ∀ h : ℝ, 0 < h → h ≤ t/2 →
      stageApproximation.{w} a (fun _ => Limit.truncated a) a.val γ (h/2).toNNReal
        (Shift.jumpKernel.{v} (b:=a) sol.admissible (h/2).toNNReal)) :
    spliceInput P F Φ X (scaling a.val γ) t := by
  obtain ⟨n,hn⟩ := enoughBands sol.admissible.2
  exact resolvedJumpSplice sol mΦ dom ap fun _ hh _ =>
    jumpKernelSquare B sol.admissible ex hn hh mΦ dom

end CriticalGeometry
