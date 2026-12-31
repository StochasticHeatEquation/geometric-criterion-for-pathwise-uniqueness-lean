import UnitWeights

/- Conditional fixed-time dimension endpoints. Only a one-state rescaling
law, explicit unit-time estimates, existence and stage convergence are left
on the two original classes. No conditional hit, covariance, support,
two-centre, backward moment or boundary measure premise appears. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Stable
  SHEClosed.Actual SHEClosed.Joint TopologicalSpace
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

local notation "FM" => FiniteMeasure ℝ
universe v w
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}
    {K : ℝ≥0 → Kernel FM FM} {Φ : FM → ℝ} {a δ : Index}
    {α γ T ρ A B C D θ β M q : ℝ}

theorem fixedFromUnit (path : Paths.PathData P F α μ X u)
    (mean : backwardHeat P F X) (tr : ∀ d, Shift.Transition P F X d (K d))
    (left : ∀ᵐ w ∂P, Tendsto (fun s => X s w) (𝓝[<] T.toNNReal) (𝓝 (X T.toNNReal w)))
    (hB : 0 ≤ B) (hq : 1 < q) (power : backwardPower P F X (scaling α γ) q B)
    (joint : spliceInput P F Φ X (scaling α γ) T)
    (scale : zoomKernel K (scaling α γ))
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (ht : 0 < T) (hr : 0 < ρ) (hr' : ρ < 1/2)
    (hit : hitEstimates (unitHit K) C)
    (hb : 0 < β) (sb : β < 1) (ratio : ∃ d : ℕ, β = (1/2:ℝ)^d)
    (hm : 0 < M) (low : positiveBoxes Φ)
    (hw : fiveWeights K (scaling α γ) ρ A)
    (eigen : ∀ ν, unitQ K (scaling α γ) (1/2) Φ ν = (1/2:ℝ)^ρ * Φ ν)
    (dr : ∀ ν, ¬ hitBox M ν → unitQ K (scaling α γ) β (wide 128) ν ≤
      (β*Real.sqrt β)*wide 128 ν)
    (htheta : 0 < θ) (reg : spectralHolder Φ D θ) :
    ∀ᵐ o ∂P, (∃ z : ℝ → ℝ≥0, Continuous z ∧
      (X T.toNNReal o : Measure ℝ) = Paths.densityMeasure z) ∧
      ∀ z : ℝ → ℝ≥0, Continuous z →
      (X T.toNNReal o : Measure ℝ) = Paths.densityMeasure z →
      ∀ I : Set ℝ, IsOpen I → (frontier {y | (z y : ℝ) = 0} ∩ I).Nonempty →
        dimH (frontier {y | (z y : ℝ) = 0} ∩ I) = ENNReal.ofReal (1 - 2 * ρ) := by
  have ad := path.adapted
  have ini := path.initial
  exact fixedFromHeat (γ:=γ) path mf dom ht hr hr' hit hb sb ratio low
    (fromFiveWeights ad ini mean tr scale hw T)
    (halfFromEigen ad ini mean tr scale mf dom eigen T)
    (covarianceFromSplice mean mf dom htheta reg joint)
    (driftFromUnit ad ini mean tr scale ht hb sb dr) hm hB hq mean power
    (fun _ _ cv eq => hitFromState ad ht left tr scale cv eq)

variable [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {N : MarkedPRM a P F}

theorem whiteDimension (sol : Gaussian.Solution W γ μ X u)
    (ex : whiteExistence.{v} γ)
    (ap : ∀ h : ℝ, 0 < h → h ≤ T/2 →
      stageApproximation.{w} δ (fun _ => Limit.atomic δ) 2 γ (h/2).toNNReal
        (Shift.whiteKernel.{v} sol.admissible (h/2).toNNReal))
    (scale : zoomKernel (Shift.whiteKernel.{v} sol.admissible) (scaling 2 γ))
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (ht : 0 < T) (hr : 0 < ρ) (hr' : ρ < 1/2)
    (hit : hitEstimates (unitHit (Shift.whiteKernel.{v} sol.admissible)) C)
    (hb : 0 < β) (sb : β < 1) (ratio : ∃ d : ℕ, β = (1/2:ℝ)^d)
    (hm : 0 < M) (low : positiveBoxes Φ)
    (hw : fiveWeights (Shift.whiteKernel.{v} sol.admissible) (scaling 2 γ) ρ A)
    (eigen : ∀ ν, unitQ (Shift.whiteKernel.{v} sol.admissible) (scaling 2 γ) (1/2) Φ ν = (1/2:ℝ)^ρ * Φ ν)
    (dr : ∀ ν, ¬ hitBox M ν → unitQ (Shift.whiteKernel.{v} sol.admissible) (scaling 2 γ) β (wide 128) ν ≤
      (β*Real.sqrt β)*wide 128 ν)
    (htheta : 0 < θ) (reg : spectralHolder Φ D θ) :
    ∀ᵐ o ∂P, (∃ z : ℝ → ℝ≥0, Continuous z ∧
      (X T.toNNReal o : Measure ℝ) = Paths.densityMeasure z) ∧
      ∀ z : ℝ → ℝ≥0, Continuous z →
      (X T.toNNReal o : Measure ℝ) = Paths.densityMeasure z →
      ∀ I : Set ℝ, IsOpen I → (frontier {y | (z y : ℝ) = 0} ∩ I).Nonempty →
        dimH (frontier {y | (z y : ℝ) = 0} ∩ I) = ENNReal.ofReal (1 - 2 * ρ) := by
  have left : ∀ᵐ w ∂P, Tendsto (fun s => X s w) (𝓝[<] T.toNNReal) (𝓝 (X T.toNNReal w)) :=
    (sol.paths.gaussian rfl).mono fun _ cw => cw.continuousWithinAt
  have pb : 0 ≤ whiteBound γ 2 := ENNReal.toReal_nonneg
  exact fixedFromUnit (γ:=γ) sol.paths (gaussianBackwardHeat sol.weakSolution)
    (Shift.white_transition sol) left (by unfold powerFactor; positivity) (by norm_num)
    (resolvedWhitePower sol (show (1:ℝ) ≤ 2 by norm_num) ex)
    (whiteSpliceOfStages sol mf dom ex ap)
    scale mf dom ht hr hr' hit hb sb ratio hm low hw eigen dr htheta reg

theorem jumpDimension (sol : LocalSolution N γ μ X u)
    (ex : jumpExistence.{v} a γ)
    (ap : ∀ h : ℝ, 0 < h → h ≤ T/2 →
      stageApproximation.{w} a (fun _ => Limit.truncated a) a.val γ (h/2).toNNReal
        (Shift.jumpKernel.{v} (b:=a) sol.admissible (h/2).toNNReal))
    (scale : zoomKernel (Shift.jumpKernel.{v} (b:=a) sol.admissible) (scaling a.val γ))
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (ht : 0 < T) (hr : 0 < ρ) (hr' : ρ < 1/2)
    (hit : hitEstimates (unitHit (Shift.jumpKernel.{v} (b:=a) sol.admissible)) C)
    (hb : 0 < β) (sb : β < 1) (ratio : ∃ d : ℕ, β = (1/2:ℝ)^d)
    (hm : 0 < M) (low : positiveBoxes Φ)
    (hw : fiveWeights (Shift.jumpKernel.{v} (b:=a) sol.admissible) (scaling a.val γ) ρ A)
    (eigen : ∀ ν, unitQ (Shift.jumpKernel.{v} (b:=a) sol.admissible) (scaling a.val γ) (1/2) Φ ν = (1/2:ℝ)^ρ * Φ ν)
    (dr : ∀ ν, ¬ hitBox M ν → unitQ (Shift.jumpKernel.{v} (b:=a) sol.admissible) (scaling a.val γ) β (wide 128) ν ≤
      (β*Real.sqrt β)*wide 128 ν)
    (htheta : 0 < θ) (reg : spectralHolder Φ D θ) :
    ∀ᵐ o ∂P, (∃ z : ℝ → ℝ≥0, Continuous z ∧
      (X T.toNNReal o : Measure ℝ) = Paths.densityMeasure z) ∧
      ∀ z : ℝ → ℝ≥0, Continuous z →
      (X T.toNNReal o : Measure ℝ) = Paths.densityMeasure z →
      ∀ I : Set ℝ, IsOpen I → (frontier {y | (z y : ℝ) = 0} ∩ I).Nonempty →
        dimH (frontier {y | (z y : ℝ) = 0} ∩ I) = ENNReal.ofReal (1 - 2 * ρ) := by
  let q := (a.val+1)/2
  have hq : 1 < q := by unfold q; linarith [a.property.1]
  have hq' : q < a.val := by unfold q; linarith [a.property.1]
  have pb : 0 ≤ jumpBound a γ q := ENNReal.toReal_nonneg
  exact fixedFromUnit (γ:=γ) sol.paths (stableBackwardHeat sol.weakSolution)
    (Shift.jump_transition sol) (stable_left sol.weakSolution (Real.toNNReal_pos.mpr ht))
    (by unfold powerFactor; positivity) hq (resolvedJumpPower sol hq.le hq' ex)
    (jumpSpliceOfStages sol mf dom ex ap)
    scale mf dom ht hr hr' hit hb sb ratio hm low hw eigen dr htheta reg

end CriticalGeometry
