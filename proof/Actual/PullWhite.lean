import Actual.PullWalsh
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Inclusion
open SheTheorem Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} {G : Filtration ℝ≥0 l} {p : Λ → Ω}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {δ : Index} {H : ℝ≥0 → Ω → ℝ → ℝ}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : Retains P F Q G p)
variable {W : WhiteNoise P F} {V : WhiteNoise Q G}
    (he : ∀ A, V.value A = W.value A ∘ p)

include h in
omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem Retains.localSquare (hL : LocallySquareIntegrable P H) :
    LocallySquareIntegrable Q (realField p H) :=
  fun t => h.law.quasiMeasurePreserving.ae (hL t)

variable [F.IsComplete P] [F.IsRightContinuous] [G.IsComplete Q] [G.IsRightContinuous]

include h he

/-- Both continuous local integrals agree on one event at every time.
The energy localizers are retained pointwise under composition. -/
theorem Retains.localWalsh (hv : SheTheorem.PredictableField F H)
    (hL : LocallySquareIntegrable P H) :
    ∀ᵐ z ∂Q, ∀ s, localIntegral V (h.realPred hv) (h.localSquare hL) s z =
      localIntegral W hv hL s (p z) := by
  have hW := (localIntegral_spec W hv hL).1
  apply localIntegral_unique V (h.realPred hv) (h.localSquare hL)
    (X:=localIntegral V (h.realPred hv) (h.localSquare hL)) (Z:=fun s => localIntegral W hv hL s ∘ p)
    (localIntegral_spec V (h.realPred hv) (h.localSquare hL)).1
  refine ⟨fun z => hW.1 (p z),?_⟩
  intro n t
  filter_upwards [h.law.quasiMeasurePreserving.ae (hW.2 n t),
    h.upTo he (hv.stopField (hv.isStoppingTime_energyStop n)) (hv.memLp_energyStop n) t]
    with z hz h' using hz.trans h'.symm

theorem Retains.whiteIdentity (hu : Paths.PredictableField F.predictable u)
    {φ : ℝ → ℝ} {hf : Gaussian.IsTest φ} (hi : Gaussian.WeakIdentity W γ μ X u hu φ hf) :
    Gaussian.WeakIdentity V γ μ (process p X) (field p u) (h.predField hu) φ hf := by
  obtain ⟨hμ,hL,hw⟩ := hi
  have hp := Gaussian.predictable_integrand hu γ (φ:=fun x => φ x.2)
    (hf.1.continuous.measurable.comp measurable_snd)
  unfold Gaussian.WeakIdentity
  dsimp only
  change Integrable φ (μ : Measure ℝ) ∧ _
  have hs : LocallySquareIntegrable Q (Gaussian.integrand γ (field p u) (fun x => φ x.2)) :=
    h.localSquare (H:=Gaussian.integrand γ u (fun x => φ x.2)) hL
  refine ⟨hμ,hs,?_⟩
  filter_upwards [h.law.quasiMeasurePreserving.ae hw,h.localWalsh he hp hL] with z hz hi' t
  obtain ⟨h1,h2,h3,h4⟩ := hz t
  rw [← hi' t] at h4
  exact ⟨h1,h2,h3,h4⟩

theorem Retains.gaussian (hi : Gaussian.Solution W γ μ X u) :
    Gaussian.Solution V γ μ (process p X) (field p u) :=
  ⟨hi.admissible,hi.nonzero,h.paths hi.paths,fun f hf =>
    h.whiteIdentity he hi.paths.predictable (hi.equation f hf)⟩

open Tight.Series
theorem Retains.whitePath {b : Scheme 2} (hi : WhitePath W b γ μ X u) :
    WhitePath V b γ μ (process p X) (field p u) :=
  ⟨hi.range,h.weak hi.data,fun f hf => h.whiteIdentity (u:=amplitude b γ u) (γ:=1)
    he (amplitude_pred b γ hi.data.predictable) (hi.equation f hf)⟩

end SHEClosed.Actual.Inclusion
