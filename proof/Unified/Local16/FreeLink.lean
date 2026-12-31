import Unified.Local16.FreeKernel
import Unified.Local16.AmplifiedState

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Gaussian Unified.Stable
open scoped NNReal
noncomputable section
namespace Unified.Local16.Control
universe v

variable {L γ : ℝ} {n : ℕ} {ψ : Fin n → ℝ → ℝ}

def FreeOnSeeds (K : ℝ≥0 → Kernel (FiniteMeasure ℝ) (FiniteMeasure ℝ))
    (L : ℝ) (ψ : Fin n → ℝ → ℝ) (d : Fin n → ℝ) : Prop :=
  ∀ R : ℕ, ∀ᶠ M : ℝ in atTop, 0 < M ∧ 0 < freeCap (8*(1+L)) M ∧
    ∀ t : ℝ≥0, (t:ℝ) ∈ Icc (1/2:ℝ) 1 → ∀ ν ∈ amplified (seed R) L 8 M,
      1/2 ≤ (K t ν).real (freeTarget ψ d (freeCap (8*(1+L)) M))


/-- The deterministic estimate required here is supplied by stable_free_kernel
or gaussian_free_kernel, with the probe and constants fixed above. -/
theorem free_on_seeds (K : ℝ≥0 → Kernel (FiniteMeasure ℝ) (FiniteMeasure ℝ))
    (L : ℝ) (ψ : Fin n → ℝ → ℝ) (d : Fin n → ℝ)
    (h : ∀ R : ℕ, ∀ᶠ M : ℝ in atTop, 0 < M ∧ 0 < freeCap (8*(1+L)) M ∧
      ∀ t : ℝ≥0, (t:ℝ) ∈ Icc (1/2:ℝ) 1 → ∀ ν : FiniteMeasure ℝ,
      1/(4*L)*M ≤ pair ν (seed R) → pair ν (SheTheorem.heatKernel 64) ≤ 8*(1+L)*M →
      1/2 ≤ (K t ν).real (freeTarget ψ d (freeCap (8*(1+L)) M))) : FreeOnSeeds K L ψ d := by
  intro R
  filter_upwards [h R] with M hM
  exact ⟨hM.1,hM.2.1,fun t ht ν hv => hM.2.2 t ht ν hv.1 hv.2⟩

/-- At each fixed free time the two-stage bound is half the uniform
first-stage probability. The choice of the last time interval remains open. -/
theorem first_free (a : Index) (hγ : 1/a.val ≤ γ ∧ γ < 1) (hL : 0 < L)
    (hne : (zoomBox L).Nonempty) (hf : ∀ i, Bright (ψ i)) (d : Fin n → ℝ)
    (hk : FreeOnSeeds (Shift.jumpKernel.{v} (b := a) hγ) L ψ d) :
    ∃ R : ℕ, ∀ᶠ M : ℝ in atTop, 1 ≤ M ∧ 0 < freeCap (8*(1+L)) M ∧
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀, δ < 1 ∧
    ∃ p : ℝ, 0 < p ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
      {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
      {D : MarkedPRM a P F} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω},
      μ ∈ zoomBox L → Unified.Stable.Solution D γ μ X u →
      ∀ t : ℝ≥0, (t:ℝ) ∈ Icc (1/2:ℝ) 1 →
      p ≤ P.real {w | X δ.toNNReal w ∈ amplified (seed R) L 8 M ∧
        X (δ.toNNReal+t) w ∈ freeTarget ψ d (freeCap (8*(1+L)) M)} := by
  obtain ⟨R,_,hs⟩ := first_amplification.{v} a hγ hL hne
  refine ⟨R,?_⟩
  filter_upwards [hk R,eventually_ge_atTop (1:ℝ)] with M hm hM
  obtain ⟨δ₀,h₀,hu⟩ := hs M hM
  refine ⟨hM,hm.2.1,δ₀,h₀,fun δ hδ => ?_⟩
  obtain ⟨ht,p,hp,h⟩ := hu δ hδ
  refine ⟨ht,(1/2)*p,by positivity,?_⟩
  intro Ω m F P hP hF hr D μ X u hμ sol t htime
  let B := X δ.toNNReal ⁻¹' amplified (seed R) L 8 M
  have hb : MeasurableSet[(isStoppingTime_const F δ.toNNReal).measurableSpace] B := by
    rw [IsStoppingTime.measurableSpace_const]
    exact sol.paths.adapted _ (amplified_meas R L 8 M)
  have hj := (Shift.jump_start_iff.mp sol.toLocal).2
  have h1 : p ≤ P.real B := h hμ sol
  refine (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  exact free_conditional (τ := fun _ => δ.toNNReal) (g := seed R) (c := 1/(4*L))
    (D := 8*(1+L)) (M := M) (hj.state_transition t) hj.1.paths (isStoppingTime_const F δ.toNNReal)
    hb hf (fun ν h₁ h₂ => hm.2.2 t htime ν ⟨h₁,h₂⟩)
    (ae_restrict_mem (show MeasurableSet B from
      ((sol.paths.adapted _).mono (F.le _) le_rfl) (amplified_meas R L 8 M)))

end Unified.Local16.Control
