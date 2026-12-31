import Unified.DotTakeover.L40.DefectSeries

/-!
Manuscript constants A₀ = C₀ + 2 = 402, C₀ = 400. The expectation and both
zooms below use the physical processes and the same filtration as the solutions.
-/
noncomputable section
open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal
namespace CriticalGeometry.L40
open SHEClosed.Joint (scaling)
open Unified.Theory14
open Unified.JointTransport.Rigidity (Spectral)
set_option maxHeartbeats 1200000
universe w z
local notation "FM" => FiniteMeasure ℝ
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {K : Local17.Physical.Law} {α γ ρ k : ℝ} {Φ : FM → ℝ}
    {μ : FM} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    {a b h l r t : ℝ}

/-- Pointwise domination from the supremum in the spectral proposition.
The zero measure is handled separately since V is zero there. -/
theorem spectralFromNormalization
    (hr : ρ ∈ Ioo (0:ℝ) (1/2)) (mf : Measurable Φ)
    (hn : ∀ ν, 0 ≤ Φ ν) (hz : Φ 0 = 0)
    (norm : IsLUB (range fun ν : Local17.Physical.State =>
      Φ ν.val / wide 128 ν.val) 1)
    (box : Local17.Physical.positiveBoxes Φ)
    (eig : ∀ b ∈ Ioc (0:ℝ) 1, ∀ ν, unitQ K k b Φ ν = b^ρ * Φ ν) :
    Spectral K k ρ Φ := by
  refine ⟨hr,mf,fun ν => ⟨hn ν,?_⟩,box,eig⟩
  by_cases h : ν = 0
  · rw [h,hz,← Local17.Physical.restore_V,Local17.restoreZero_zero]
  let y : Local17.Physical.State := ⟨ν,h⟩
  have vpos : 0 < wide 128 ν := by
    have vp : 0 < Local17.Physical.V y :=
      Local17.weight_pos Local17.Physical.yp Local17.Physical.zn (1/4) 8 y
    exact vp.trans_eq (Local17.Physical.weight_formula y)
  exact (div_le_one vpos).mp (norm.1 (mem_range_self y))

/-- The V8 defect at terminal time s+2h, written without the stepLoss quotient. -/
def manuscriptDefect (P : Measure Ω) (F : Filtration ℝ≥0 m) (Φ : FM → ℝ)
    (X Y : Paths.Process Ω) (k ρ h s x : ℝ) (ω : Ω) : ℝ :=
  let l := s+2*h
  let Z := fun r w => Real.sqrt (atZoom Φ X k r l x w * atZoom Φ Y k r l x w)
  Z (402*h) ω - (402:ℝ)^ρ * P[Z h | F (s-400*h).toNNReal] ω

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
theorem manuscriptDefect_eq (s x : ℝ) :
    manuscriptDefect P F Φ X Y k ρ h s x = localDefect P F Φ X Y k ρ h s x := by
  rw [localDefect_eq]
  unfold zoomLoss
  rw [show s+2*h-402*h = s-400*h by ring]
  rfl

theorem manuscriptScale_eq (n : ℕ) : (402:ℝ) ^ (-(n:ℤ)) = scale n := by
  rw [zpow_neg,zpow_natCast,scale,inv_pow]

/-- The original claim, with the allowed cutoff enlarged to include positivity,
space and time integrability and almost sure positivity of every section. -/
def Manuscript (P : Measure Ω) (F : Filtration ℝ≥0 m) (Φ : FM → ℝ)
    (X Y : Paths.Process Ω) (k ρ : ℝ) : Prop :=
  ∀ τ T : ℝ, 0 < τ → τ < T →
    let h := fun n : ℕ => (402:ℝ)^(-(n:ℤ))
    let D := fun n s x => manuscriptDefect P F Φ X Y k ρ (h n) s x
    let f := fun n s x => Real.exp (-Real.sqrt (1+x^2)) * (h n)^(-ρ) * (∫ ω, D n s x ω ∂P)
    (∀ᶠ n in atTop, 400*h n < τ ∧
      (∀ s ∈ Icc τ T, ∀ x, Integrable (D n s x) P ∧ (0 ≤ᵐ[P] D n s x)) ∧
      (∀ s ∈ Icc τ T, Integrable (f n s)) ∧
      IntegrableOn (fun s => ∫ x, f n s x) (Icc τ T)) ∧
    Tendsto (fun n => ∫ s in Icc τ T, ∫ x, f n s x) atTop (𝓝 0)

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
/-- Pull the deterministic inverse power inside both integrals. -/
theorem literalIntegrand (n : ℕ) (s x : ℝ) :
    Real.exp (-Real.sqrt (1+x^2)) * ((402:ℝ)^(-(n:ℤ)))^(-ρ) *
      (∫ w, manuscriptDefect P F Φ X Y k ρ ((402:ℝ)^(-(n:ℤ))) s x w ∂P) =
    scale n^(-ρ) * (weight x * stepLoss P F Φ X Y k ρ n s x) := by
  rw [manuscriptScale_eq,manuscriptDefect_eq,localDefect_eq]
  unfold weight stepLoss expectedLoss
  ring

theorem originalOfSpectral (pair : SharedZoomDriver P F K α γ μ X Y u v)
    (hm : μ ≠ 0) (q : Spectral K (scaling α γ) ρ Φ) :
    Manuscript P F Φ X Y (scaling α γ) ρ := by
  intro τ T hτ hT h D f
  have decay := (defectFromSpectral pair hm q).2 τ T hτ hT
  have eq (n : ℕ) (s : ℝ) :
      f n s = fun x => scale n^(-ρ) *
        (weight x * stepLoss P F Φ X Y (scaling α γ) ρ n s x) :=
    funext fun x => literalIntegrand n s x
  constructor
  · filter_upwards [decay.1] with n en
    have cut : 400*h n < τ := by unfold h; rw [manuscriptScale_eq]; exact en.1
    refine ⟨cut,?_,?_,?_⟩
    · intro s hs x
      unfold D
      rw [manuscriptDefect_eq]
      have step := actualDrop pair hm q (h := h n) (by unfold h; positivity)
        (cut.trans_le hs.1) x
      exact ⟨step.1,step.2.1⟩
    · intro s hs
      rw [eq]
      exact (en.2.1 s hs).const_mul _
    · simp_rw [eq,integral_const_mul]
      exact en.2.2.2.const_mul _
  · have lim := (defect_decay_proof pair hm q τ T hτ hT).2
    refine lim.congr' (Eventually.of_forall ?_)
    intro n
    dsimp only [f,D,h]
    simp_rw [manuscriptScale_eq,manuscriptDefect_eq]

/-- Only clauses of the given spectral proposition enter this general statement.
In particular it is independent of the choice of dyadic witness and Hölder exponent. -/
theorem defect_decay_original (pair : SharedZoomDriver P F K α γ μ X Y u v)
    (hm : μ ≠ 0) (hr : ρ ∈ Ioo (0:ℝ) (1/2)) (mf : Measurable Φ)
    (hn : ∀ ν, 0 ≤ Φ ν) (hz : Φ 0 = 0)
    (norm : IsLUB (range fun ν : Local17.Physical.State => Φ ν.val / wide 128 ν.val) 1)
    (box : Local17.Physical.positiveBoxes Φ)
    (eig : ∀ b ∈ Ioc (0:ℝ) 1, ∀ ν, unitQ K (scaling α γ) b Φ ν = b^ρ * Φ ν) :
    Manuscript P F Φ X Y (scaling α γ) ρ :=
  originalOfSpectral pair hm (spectralFromNormalization hr mf hn hz norm box eig)

end CriticalGeometry.L40

