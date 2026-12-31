import Unified.Laplace30.PureShort
open MeasureTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local17.Physical
open Unified.Local16.Window05 (massPower)
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.ShortTransfer
universe u
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}

variable {ι : Type*} {τ : ι → ℝ≥0} {q b R C e : ℝ} {κ : ℝ≥0 → Terminal}

theorem rowsAt.receive (h : rowsAt.{u} γ τ (fun _ => q) (fun _ => b) (fun _ => R) C e B)
    (realized : ∀ μ : State, ∃ (X : Paths.Process Ω) (v : Paths.Field Ω),
      SchemePath d B.scheme γ μ X v ∧ ∀ t, P.map (X t) = κ t μ)
    {t : ℝ≥0} (ht : t ∈ range τ) :
    ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Function.support f ⊆ Metric.closedBall 0 (2+3/4*R*Real.sqrt q) →
      Test f (((q^b)^2)⁻¹) →
      Hit27.ShortError (κ t) f (t:ℝ) (massPower α γ) C e := by
  obtain ⟨j,rfl⟩ := ht
  exact to_continuous (h Ω P F d κ realized j)

/-- One regularization subsequence and one error for all fixed finite grids,
including all centers and all tests. The denominator is the prescribed d n. -/
theorem select_regularizations (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (grid : VanishingGrid.{u} α γ) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (ι : ℕ → Type*) [∀ i, Finite (ι i)] (T : ∀ i, ι i → ℝ≥0), (∀ i j, 0 < T i j) →
    ∀ (q b R d : ℕ → ℝ), (∀ n, 0 < d n) →
    ∀ B : ℕ → Strong.Fixed α,
      Tendsto (fun n => (B n).ξ) atTop (𝓝 0) →
      (∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, Icc (-r) r ⊆ (B n).A) →
    ∃ (e : ℕ → ℝ) (p : ℕ → ℕ), (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      Tendsto (fun n => e n / d n) atTop (𝓝 0) ∧ StrictMono p ∧
      Tendsto (fun n => (B (p n)).ξ) atTop (𝓝 0) ∧
      (∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, Icc (-r) r ⊆ (B (p n)).A) ∧
      ∀ i, ∀ᶠ n in atTop, rowsAt.{u} γ (T i) (fun _ => q i) (fun _ => b i)
        (fun _ => R i) C (e n) (B (p n)) := by
  obtain ⟨C,hC,h⟩ := finite_grids.{u} ha hg grid
  refine ⟨C,hC,?_⟩
  intro ι ins T ht q b R d hd B hx hr
  obtain ⟨e,ξ,M,he,he₀,he',hξ,hp⟩ := h ι T ht q b R d hd
  obtain ⟨p,hm,hx'⟩ := threshold_diagonal hx hr hξ
  exact ⟨e,p,he,he₀,he',hm,hx.comp hm.tendsto_atTop,
    fun r h => hm.tendsto_atTop.eventually (hr r h),
    hp (B ∘ p) (Eventually.of_forall fun n => hx' n _ le_rfl)⟩

end Unified.Laplace30.ShortTransfer
