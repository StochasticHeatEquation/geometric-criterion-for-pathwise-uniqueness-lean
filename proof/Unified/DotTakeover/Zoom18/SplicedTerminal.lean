import Unified.DotTakeover.Zoom18.OrdinaryImports

/-! Candidate for spliced-terminal-law-proof.  The upper time s is the
    original scale.  The actual elapsed time in the approximation is s-r. -/
open MeasureTheory ProbabilityTheory Set SheTheorem Unified Unified.Stable
open SHEClosed.Actual SHEClosed.Joint CriticalGeometry
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.Group11.Splice
universe v
local notation "FM" => FiniteMeasure ℝ
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {μ : FM} {α γ s r k : ℝ} {a δ : Index}
    {layer : ∀ n : ℕ, 0 < n → Limit.Layer δ n}

/-- Both prices refer to the same coupling. Its second marginal is the
product of the two output laws. No nonzero hypothesis on μ is used. -/
theorem transfer {K : Kernel FM FM} [IsMarkovKernel K]
    (path : Paths.PathData P F α μ X u)
    (hs : 0 < s) (hr : r ∈ Ico (s/2) s) (hk : 0 ≤ k)
    (st : stageApproximation.{0} δ layer α γ (s-r).toNNReal K)
    (eq : P.map (X (s-r).toNNReal) = K μ) (x y : ℝ) :
    replacements (P.map (X (s-r).toNNReal)) r k x y
      (sidePrice μ s k x y) (sidePrice μ s k y x) := by
  have hp := sub_pos.mpr hr.2
  have ht := Real.toNNReal_pos.mpr hp
  obtain ⟨S,l,Q,p,G,c,D,N,hn,hg,lim,law⟩ := st μ
  have e : stateAt P X (s-r).toNNReal = (⟨K μ,inferInstance⟩ : ProbabilityMeasure FM) :=
    ProbabilityMeasure.toMeasure_injective eq
  rw [← e] at law
  exact pathTransfer D (fun i => layer (N i) (hn i)) (.power : SHEClosed.Conditional.Scheme α)
    hn hg path ht lim law hs ⟨hr.1,hr.2.le⟩
    (by rw [Real.coe_toNNReal _ hp.le]; ring) hk x y

variable [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {D : MarkedPRM a P F}

theorem white (h : Gaussian.WeakSolution W γ μ X u)
    (hs : 0 < s) (hr : r ∈ Ico (s/2) s) (x y : ℝ) :
    let k := scaling 2 γ
    replacements (P.map (X (s-r).toNNReal)) r k x y
      (sidePrice μ s k x y) (sidePrice μ s k y x) := by
  have path := Regularity.gaussian_paths h
  have hs₀ := Theory02.WhiteTerminal.whiteStart h path
  have ht := Real.toNNReal_pos.mpr (sub_pos.mpr hr.2)
  exact transfer path hs hr (scalingPositive (by norm_num : (1:ℝ) < 2) le_rfl h.admissible.2)
    (Theory02.WhiteTerminal.approximation.{v} h.admissible ht)
    (Shift.white_from_state hs₀ _) x y

theorem jump (h : LocalWeakSolution D γ μ X u)
    (hs : 0 < s) (hr : r ∈ Ico (s/2) s) (x y : ℝ) :
    let k := scaling a.val γ
    replacements (P.map (X (s-r).toNNReal)) r k x y
      (sidePrice μ s k x y) (sidePrice μ s k y x) := by
  have path := Regularity.stable_paths h
  have hs₀ := Theory01.JumpTerminal.start h path
  have ht := Real.toNNReal_pos.mpr (sub_pos.mpr hr.2)
  exact transfer path hs hr (scalingPositive a.property.1 a.property.2.le h.admissible.2)
    (Theory01.JumpTerminal.approximation.{v} (δ:=a) h.admissible ht)
    (Shift.jump_from_state hs₀ _) x y

end SHEUnified.Group11.Splice
