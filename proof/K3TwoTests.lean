import K3ZoomError

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem CriticalGeometry
open Unified.Theory12.HAP Unified.Theory06.Vague
open scoped NNReal ENNReal
namespace SHEUnified.K3.Zoom

open Unified
theorem two_tests (k M : ℝ) {ψ : ℝ → ℝ} (hc : Continuous ψ) (hs : HasCompactSupport ψ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ R ρ : ℝ, 0 < R ∧ 0 < ρ ∧ ∀ᶠ d in 𝓝[>] (0:ℝ), d < 1 ∧
      ∀ (ν : FiniteMeasure ℝ) (v : ℝ → ℝ≥0) {γ : ℝ} {f g : ℝ → ℝ},
      Measurable v → (ν : Measure ℝ) = Paths.densityMeasure v →
      γ < 1 → Continuous f → (∀ x, 0 ≤ f x) → Integrable g → 0 ≤ᵐ[volume] g →
      mass128 g ≤ M → (∫ x in Icc (-R) R, |(v x : ℝ) - transform γ f g x|) < ρ →
      |(∫ x, ψ x ∂(ν : Measure ℝ)) - ∫ x, ψ x * transform γ f g x| < ε ∧
      |(∫ x, ψ x ∂(zoomState ν (1-d) k 0 : Measure ℝ)) - ∫ x, ψ x * transform γ f g x| < ε := by
  obtain ⟨R,C,r,c,H⟩ := uniform_read k hc hs
  obtain ⟨B,b,h⟩ := target_mass r M
  obtain ⟨L,hL⟩ := hs.exists_bound_of_continuous hc
  let A := C + |L|
  have a : 0 < A := by unfold A; positivity
  let η := ε / (2*(B+1))
  have e : 0 < η := by unfold η; positivity
  have eb : η * B < ε/2 := by
    have ee : η * (2*(B+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨R,ε/(2*A),r,by positivity,?_⟩
  filter_upwards [H η e] with d hd
  refine ⟨hd.1,?_⟩
  intro ν v γ f g mv hv hg cf nf ig ng hm err
  obtain ⟨it,bt⟩ := h hg cf nf ig ng hm
  have iv : Integrable (fun y => (v y : ℝ)) := by
    have hi := integrable_const (μ:=ν.toMeasure) (1:ℝ)
    rw [hv,Paths.densityMeasure,integrable_withDensity_iff_integrable_smul mv] at hi
    simpa [NNReal.smul_def] using hi
  have bound (φ : ℝ → ℝ) (cp : Continuous φ)
      (out : ∀ x, x ∉ Icc (-R) R → ψ x = 0 ∧ φ x = 0)
      (bd : ∀ x, |φ x| ≤ A ∧ |φ x - ψ x| ≤ η) :
      |(∫ x, φ x ∂(ν : Measure ℝ)) - ∫ x, ψ x * transform γ f g x| < ε := by
    have eq : (∫ x, φ x ∂(ν : Measure ℝ)) = ∫ x, φ x * (v x : ℝ) := by
      rw [hv,Paths.densityMeasure,integral_withDensity_eq_integral_smul mv]
      simp [NNReal.smul_def,mul_comm]
    rw [eq]
    refine lt_of_le_of_lt (test_error iv it cp hc out bd) ?_
    have t := (lt_div_iff₀ (by positivity : 0 < 2*A)).mp err
    nlinarith [mul_le_mul_of_nonneg_left bt e.le]
  rw [read_zoom ν hd.1 k hc]
  constructor
  · apply bound ψ hc (fun x hx => ⟨(hd.2.1 x hx).1,(hd.2.1 x hx).1⟩)
    intro x
    rw [sub_self,abs_zero]
    have l := hL x
    rw [Real.norm_eq_abs] at l
    exact ⟨by unfold A; linarith [le_abs_self L],e.le⟩
  apply bound _ (by unfold read; fun_prop) hd.2.1
  intro x
  exact ⟨(hd.2.2 x).1.trans (le_add_of_nonneg_right (abs_nonneg _)),(hd.2.2 x).2⟩
#print axioms two_tests
end SHEUnified.K3.Zoom