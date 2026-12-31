import Actual.ObservedPast
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.PathSpace
open Limit

open Driven Stable SheTheorem
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
variable {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {Z : Ω → Space}
    {α δ : Index} {a γ : ℝ} {k : ℕ → ℕ}

omit [F.IsRightContinuous] in
theorem display_input {X : ∀ n, Ωn n → Space × ArrayR} {A : Ω → ArrayR}
    (hf : ∀ t, seen Z t ≤ F t)
    (law : TendstoInDistribution X atTop (fun ω => (Z ω,A ω)) Pn P) :
    Paths.PredictableField F.predictable (display Z) ∧ LocalField P (display Z) ∧
    path (display Z) = Z := by
  have hm : AEMeasurable Z P := law.aemeasurable_limit.fst
  have hz : Measurable Z := meas_ae (P:=P) (F:=F) hm.measurable_mk hm.ae_eq_mk
  have h : pastFilter hz ≤ F := hf
  exact ⟨display_pred h,display_local h,path_display h⟩

theorem gaussian_law (W : WhiteNoise P F)
    (B : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (μ : FiniteMeasure ℝ)
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (hf : ∀ t, seen Z t ≤ F t)
    (law : TendstoInDistribution
      (fun n => pairAt (B n) (atomic δ (hp n)) μ (.power (α:=2)) (hp n) (white_range hg hg'))
      atTop (fun ω => (Z ω,white W ω)) Pn P) :
    path (display Z) = Z ∧ ∃ Y : Paths.Process Ω, Gaussian.WeakSolution W γ μ Y (display Z) := by
  obtain ⟨hv,hl,he⟩ := display_input hf law
  exact ⟨he,gaussian_solution W B μ hp hk hg hg' hv hl (by rw [he]; exact law)⟩

theorem stable_law (D : MarkedPRM α P F)
    (B : ∀ n, MarkedPRM α (Pn n) (Fn n)) (μ : FiniteMeasure ℝ)
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (hg : 1/(α.val:ℝ) ≤ γ) (hg' : γ < 1) (hf : ∀ t, seen Z t ≤ F t)
    (law : TendstoInDistribution
      (fun n => pairAt (B n) (truncated α (hp n)) μ (.power (α:=α.val)) (hp n) (stable_range α hg hg'))
      atTop (fun ω => (Z ω,stable D ω)) Pn P) :
    path (display Z) = Z ∧ ∃ Y : Paths.Process Ω, LocalWeakSolution D γ μ Y (display Z) := by
  obtain ⟨hv,hl,he⟩ := display_input hf law
  exact ⟨he,stable_solution D B μ hp hk hg hg' hv hl (by rw [he]; exact law)⟩

end SHEClosed.Actual.PathSpace
