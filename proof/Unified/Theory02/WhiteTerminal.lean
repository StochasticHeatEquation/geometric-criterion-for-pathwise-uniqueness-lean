import Actual.TerminalLaw
import Unified.ResolveSemigroup

/- Fixed-time Gaussian laws for deterministic finite starts, including zero. -/
open Filter Set MeasureTheory Unified SheTheorem Unified.Stable
open SHEClosed.Actual SHEClosed.Actual.Slice SHEClosed.Actual.Tight
open scoped NNReal ENNReal Topology

noncomputable section
namespace Unified.Theory02.WhiteTerminal

attribute [local instance] Slice.measure_borel Slice.measure_countable

variable {μ : FiniteMeasure ℝ} {γ : ℝ} {t : ℝ≥0}

/-- The weak equation and the fixed-time representatives suffice even at zero. -/
theorem whiteStart {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {X : Paths.Process Ω} {u : Paths.Field Ω}
    (h : Gaussian.WeakSolution W γ μ X u) (p : Paths.PathData P F 2 μ X u) :
    Shift.WhiteStart W γ (fun _ => μ) X u := by
  refine ⟨⟨h.admissible,⟨p.adapted,p.initial,p.cadlag,p.gaussian,p.predictable,p.leftDensity⟩,?_⟩,
    p.fixed⟩
  intro f hf
  obtain ⟨hi,hl,he⟩ := h.equation f hf
  exact ⟨hl,he.mono fun _ hw => ⟨hi,hw⟩⟩

/-- The witness space in GaussianAt belongs to Type 0. -/
def kernelLaw (hγ : 1/2 ≤ γ ∧ γ < 1) (t : ℝ≥0) (μ : FiniteMeasure ℝ) : Marginal :=
  ⟨Shift.whiteKernel.{0} hγ t μ,inferInstance⟩

theorem identify (hγ : 1/2 ≤ γ ∧ γ < 1) {p : Marginal} (h : GaussianAt γ μ t p) :
    p = kernelLaw hγ t μ := by
  obtain ⟨Ω,m,P,hP,F,hc,hr,W,X,u,hw,hx,_,he⟩ := h
  apply ProbabilityMeasure.toMeasure_injective
  exact he.symm.trans (Shift.white_from_state (whiteStart hw hx) t)

theorem common_limit (hγ : 1/2 ≤ γ ∧ γ < 1) {p : ℕ → Marginal}
    (h : TerminalClause (GaussianAt γ μ t) p) :
    Tendsto p atTop (𝓝 (kernelLaw hγ t μ)) :=
  h.2 _ fun _ => identify hγ

theorem finite_limit (μ : FiniteMeasure ℝ) (hγ : 1/2 ≤ γ ∧ γ < 1) (ht : 0 < t) :
    Tendsto (fun n : ℕ => gaussianLaw (madeDriver auxiliaryIndex) μ hγ.1 hγ.2 ht
      (k:=n+2) (Nat.succ_pos _)) atTop (𝓝 (kernelLaw hγ t μ)) :=
  common_limit hγ (gaussian_finite_terminal_law μ hγ.1 hγ.2 ht)

theorem gaussianAt_iff (hγ : 1/2 ≤ γ ∧ γ < 1) (ht : 0 < t) {p : Marginal} :
    GaussianAt γ μ t p ↔ p = kernelLaw hγ t μ := by
  refine ⟨identify hγ,fun e => ?_⟩
  rw [e]
  exact (gaussian_finite_terminal_law μ hγ.1 hγ.2 ht).limit (finite_limit μ hγ ht)

/-- The driving spaces may vary with n. The limiting witness still lives in Type 0. -/
theorem array_limit {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)]
    [∀ n, (Fn n).IsRightContinuous] {δ : Index} (D : ∀ n, MarkedPRM δ (Pn n) (Fn n))
    (μ : FiniteMeasure ℝ) {j : ℕ → ℕ} (hp : ∀ n, 0 < j n) (hj : Tendsto j atTop atTop)
    (hγ : 1/2 ≤ γ ∧ γ < 1) (ht : 0 < t) :
    Tendsto (fun n => gaussianLaw (D n) μ hγ.1 hγ.2 ht (hp n))
      atTop (𝓝 (kernelLaw hγ t μ)) :=
  common_limit hγ (gaussian_laws μ hp hj D hγ.1 hγ.2 ht)

theorem auxiliary_value : auxiliaryIndex.val = (3:ℝ)/2 := rfl

theorem atomic_variance {k : ℕ} (hk : 0 < k) :
    2 * (k:ℝ)^2 * (1/(k:ℝ))^2 = (Real.sqrt 2)^2 := by
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hk' : (k:ℝ) ≠ 0 := by positivity
  field_simp

end Unified.Theory02.WhiteTerminal
