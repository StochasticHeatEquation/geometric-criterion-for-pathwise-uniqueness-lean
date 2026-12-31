import Unified.LipEnergy
import Unified.LipIndex
import Unified.LipMildBase
import Unified.LipSupport

/-! Stopped difference of the two convolution integrands. The spatial
support will only be used for changing the integrability exponent. -/
open MeasureTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Couple.Lip
open Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T r t : ℝ≥0} {τ : Ω → WithTop ℝ≥0}
    {u v : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {M N L : ℝ≥0 → Ω → Space}
variable {b : ℝ → ℝ → ℝ} {A : Set ℝ} {K α : ℝ} {d : ℝ≥0}

structure Coefficient (b : ℝ → ℝ → ℝ) (A : Set ℝ) (K : ℝ) : Prop where
  meas : Measurable (Function.uncurry b)
  nonneg : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r
  lip : ∀ (y : ℝ) (r s : ℝ≥0), |b y r - b y s| ≤ K * |(r : ℝ) - s|
  supp : ∀ y ∉ A, ∀ r : ℝ≥0, b y r = 0
  set : MeasurableSet A

theorem shifted_coeff (hA : MeasurableSet A) {ξ γ : ℝ} (hξ : 0 < ξ)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) :
    Coefficient (shifted A ξ γ) A (γ * ξ ^ (γ - 1)) := by
  refine ⟨shifted_measurable hA ξ γ, ?_, fun y r s => shifted_lipschitz A y hξ hγ hg s r,
    ?_, hA⟩
  · intro y r
    have h := (shifted_increment A y hξ hγ hg r.val_nonneg).1
    simpa [show shifted A ξ γ y 0 = 0 by simp [shifted]] using h
  · intro y hy r
    exact indicator_of_notMem hy _

def kernel (b : ℝ → ℝ → ℝ) (T : ℝ≥0) (u : Paths.Field Ω) :=
  Conv.integrand T 1 (amp b u)

def driver (b : ℝ → ℝ → ℝ) (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0)
    (u v : Paths.Field Ω) (s : ℝ≥0) (ω : Ω) (y : ℝ) : Space :=
  if (s : WithTop ℝ≥0) ≤ τ ω then kernel b T u s ω y - kernel b T v s ω y else 0

theorem driver_pred (hτ : IsStoppingTime F τ) (hb : Coefficient b A K)
    (hu : Paths.PredictableField F.predictable u) (hv : Paths.PredictableField F.predictable v)
    (T : ℝ≥0) : Tail.Pred F (driver b T τ u v) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm : MeasurableSet {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ τ p.2} := by
    have ht : MeasurableSet {p : ℝ≥0 × Ω | p.1 = 0} :=
      Picard.predictable_time (F := F) (measurableSet_singleton 0)
    convert ht.union (predictable_stochasticInterval hτ) using 1
    ext ⟨s,ω⟩
    simp only [mem_union,mem_ofPred_eq]
    rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with h|h
    · subst s
      simp
    · simp [h,h.ne']
  exact Measurable.ite (measurable_fst hm)
    ((integrand_pred (amp_pred hb.meas hu) T 1).sub
      (integrand_pred (amp_pred hb.meas hv) T 1)) measurable_const

omit m in
theorem driver_inner (b : ℝ → ℝ → ℝ) (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0)
    (u v : Paths.Field Ω) (x : Space) (s : ℝ≥0) (ω : Ω) (y : ℝ) :
    inner ℝ x (driver b T τ u v s ω y) =
    if (s : WithTop ℝ≥0) ≤ τ ω then inner ℝ x (kernel b T u s ω y) -
      inner ℝ x (kernel b T v s ω y) else 0 := by
  unfold driver
  split <;> simp [inner_sub_right]

omit m in
theorem kernel_late (b : ℝ → ℝ → ℝ) (u v : Paths.Field Ω)
    {x : Space} (hx : Earlier T t x) (s : ℝ≥0) (ω : Ω) (y : ℝ) (hs : t < s) :
    inner ℝ x (kernel b T u s ω y) = 0 ∧ inner ℝ x (kernel b T v s ω y) = 0 := by
  simp [kernel, Conv.integrand,real_inner_smul_right,hx s y hs]

end Unified.Couple.Lip
