import SpliceProjection

/- Original one-state inputs for the conditional splice. Every
probability space in stageApproximation is for one deterministic start.
The Markov identity separately concerns the original filtration. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Stable
  SHEClosed.Actual SHEClosed.Joint
open scoped Topology NNReal ENNReal
namespace CriticalGeometry
local notation "FM" => FiniteMeasure ℝ
universe v

noncomputable def stageApproximation (δ : Index) (layer : ∀ n : ℕ, 0 < n → Limit.Layer δ n)
    (α γ : ℝ) (T : ℝ≥0) (K : Kernel FM FM) [IsMarkovKernel K] : Prop :=
  ∀ ν : FM, ∃ (Ωn : ℕ → Type v) (mn : ∀ n, MeasurableSpace (Ωn n))
      (Pn : ∀ n, Measure (Ωn n)) (_ : ∀ n, IsProbabilityMeasure (Pn n))
      (Fn : ∀ n, Filtration ℝ≥0 (mn n)) (_ : ∀ n, (Fn n).IsComplete (Pn n))
      (D : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (N : ℕ → ℕ) (hn : ∀ n, 0 < N n)
      (hg : γ ∈ Icc (0:ℝ) 1), Tendsto N atTop atTop ∧
      stateLimit (stageLaws D (fun n => layer (N n) (hn n))
        (.power : SHEClosed.Conditional.Scheme α) hn hg ν T) ⟨K ν,inferInstance⟩

variable {α γ T h k M : ℝ} {δ : Index} {layer : ∀ n : ℕ, 0 < n → Limit.Layer δ n}
    {K : Kernel FM FM}

theorem halfReplacements [IsMarkovKernel K]
    (a : stageApproximation.{v} δ layer α γ (h/2).toNNReal K)
    (hh : 0 < h) (hk : 0 ≤ k) (ν : FM) (g : ∀ᵐ ξ ∂K ν, ξ ∈ Shift.regularMeasures) (x y : ℝ) :
    replacements (K ν) (h/2) k x y (sidePrice ν h k x y) (sidePrice ν h k y x) := by
  obtain ⟨Ωn,mn,Pn,pn,Fn,fn,D,N,hn,hg,lim,law⟩ := a ν
  exact stageTransfer (B:=⟨K ν,inferInstance⟩) (T:=(h/2).toNNReal) D _ _ hn hg (Real.toNNReal_pos.mpr (by positivity)) g lim law hh
    ⟨le_rfl,half_le_self hh.le⟩ (by rw [Real.coe_toNNReal _ (by positivity)]; ring) hk x y

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {a : Index} {B : MarkedPRM a P F} {μ : FM}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {Φ : FM → ℝ}

theorem whiteSplice (sol : Gaussian.Solution W γ μ X u)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (law : ∀ h : ℝ, 0 < h → h ≤ T/2 → ∃ K : Kernel FM FM, ∃ _ : IsMarkovKernel K,
      Shift.WhiteMarginal Ω γ (h/2).toNNReal K ∧
      stageApproximation.{v} δ (fun _ => Limit.atomic δ) 2 γ (h/2).toNNReal K ∧
      kernelSquare K Φ (scaling 2 γ) h M) :
    spliceInput P F Φ X (scaling 2 γ) T := by
  apply spliceFromKernel sol.paths (gaussianBackwardHeat sol.weakSolution) mΦ dom
    (le_max_right M (4*2^(scaling 2 γ)))
  intro h hh hs
  obtain ⟨K,mk,t,p,b⟩ := law h hh hs
  refine ⟨K,(Shift.white_start_iff.mp sol).2.transition t,fun ν x =>
    (b ν x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),?_⟩
  exact halfReplacements p hh (scalingPositive (by norm_num) le_rfl sol.admissible.2)

theorem jumpSplice (sol : LocalSolution B γ μ X u)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (law : ∀ h : ℝ, 0 < h → h ≤ T/2 → ∃ K : Kernel FM FM, ∃ _ : IsMarkovKernel K,
      Shift.JumpMarginal Ω a γ (h/2).toNNReal K ∧
      stageApproximation.{v} a (fun _ => Limit.truncated a) a.val γ (h/2).toNNReal K ∧
      kernelSquare K Φ (scaling a.val γ) h M) :
    spliceInput P F Φ X (scaling a.val γ) T := by
  apply spliceFromKernel sol.paths (stableBackwardHeat sol.weakSolution) mΦ dom
    (le_max_right M (4*2^(scaling a.val γ)))
  intro h hh hs
  obtain ⟨K,mk,t,p,b⟩ := law h hh hs
  refine ⟨K,(Shift.jump_start_iff.mp sol).2.transition t,fun ν x =>
    (b ν x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),?_⟩
  exact halfReplacements p hh (scalingPositive a.property.1 a.property.2.le sol.admissible.2)

end CriticalGeometry
