import Unified.Theory05.WhiteDampedRead
import Unified.Theory05.WhiteDampedWalsh

noncomputable section
namespace Theory05.Walsh.Shift
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Conv
open scoped NNReal ENNReal InnerProductSpace BoundedContinuousFunction
open Unified.Local16
open Damped

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} {F : Filtration ℝ≥0 m}
  {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
  {A : ℝ →ᵇ ℝ} {γ N r : ℝ} {δ T : ℝ≥0}


variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
  (W : WhiteNoise P F)

/-- Gaussian short spatial control, damped mild equation. The same tilted
law, shifted driver, and undamped Walsh process enter both equations.
The transported process is identified at all times on a single event. -/
theorem white_damped_walsh (sc : Scalar W) (reg : ContinuousEnergy F P)
    (sol : Gaussian.Solution W γ μ X u) (A : ℝ →ᵇ ℝ) (hs : HasCompactSupport A)
    (hN : 0 < N) (hd : δ ∈ Ioo 0 1) :
    let K := kernel A u γ N δ
    let pk := kernel_pred A.continuous.measurable sol.paths.predictable γ N δ
    let lk := kernel_local P A.continuous hs u sol.admissible.2.le N δ
    let Q := law P (likelihood W pk lk δ)
    ∃ _hq : IsProbabilityMeasure Q, ∃ hQ : Q ≪ P, P ≪ Q ∧
      ∃ _hc : F.IsComplete Q, ∃ V : WhiteNoise Q F, V.value = Noise.value W K ∧
        (∀ f (hf : Gaussian.IsTest f), Tilted V γ μ X u sol.paths.predictable A N δ f hf) ∧
        ∃ hT : (δ:ℝ) ≤ 1, ∃ J L,
          let hf := (gaussian_clock sol δ).filter_mono hQ.ae_le
          let hr := rate_nonneg A δ
          Tail.Walsh V basis (integrand_pred sol.paths.predictable δ γ) hf J ∧
          Tail.Walsh V basis (Damped.pred hT hr sol.paths.predictable γ) (Damped.finite hr hf) L ∧
          ∀ᵐ ω ∂Q, Convolution.Formula δ hT μ u A N δ J ω ∧
            (∀ t, L t ω = Volterra.transport hT hr (J t ω)) ∧
            Damped.Formula δ hT μ u A N J L ω := by
  intro K pk lk Q
  obtain ⟨hq,hQ,hP,hc,V,hv,hw,ht⟩ :=
    white_tilted_convolution W sc reg sol A.continuous hs hN hd
  obtain ⟨hT,J,hJ,hj⟩ := ht δ ⟨hd.1,le_rfl⟩
  have hf := (gaussian_clock sol δ).filter_mono hQ.ae_le
  have hr := rate_nonneg A δ
  obtain ⟨L,hL⟩ := Tail.walsh_exists basis V (Damped.pred hT hr sol.paths.predictable γ)
    (Damped.finite hr hf)
  have he := through (hu := sol.paths.predictable) (hf := hf) hT hr hJ hL
  have hi := source_paths (A := A) A.continuous hs sol.paths.predictable sol.admissible.2.le N
    (gaussian_clock sol δ)
  refine ⟨hq,hQ,hP,hc,V,hv,hw,hT,J,L,hJ,hL,?_⟩
  filter_upwards [hj,he,hi.filter_mono hQ.ae_le] with ω h₁ h₂ h₃
  exact ⟨h₁,h₂,Damped.formula (A := A) hT sol.paths.predictable h₁ h₃ (h₂ δ)⟩

end Theory05.Walsh.Shift
