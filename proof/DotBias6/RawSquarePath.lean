import DotBias6.RawSquare
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Local16 Unified.Tail Unified.BridgeScale
open scoped NNReal ENNReal RealInnerProductSpace Classical
noncomputable section
namespace DotBias6


variable {N M : Measure Point} [SFinite N] [SFinite M] {f g : Point → ℝ}
theorem cross_diff (hf : Integrable f N) (hg : Integrable g M)
    (hN : ∀ᵐ p ∂N, N.restrict (fibre p.1) = Measure.dirac p)
    (hM : ∀ t, M.restrict (fibre t) = 0) :
    ((∫ p, f p ∂N) - ∫ p, g p ∂M)^2 =
      (∫ p, f p ^ 2 ∂N) + 2 * ((∫ p, f p * (pastRaw N f p.1 - pastRaw M g p.1) ∂N)
      - (∫ p, g p * (pastRaw N f p.1 - pastRaw M g p.1) ∂M)) := by
  have h₁ := cross_identity hf hf
  have h₂ := cross_identity hg hg
  have h₃ := cross_identity hf hg
  have hd : (∫ p, f p * (∫ q in fibre p.1, f q ∂N) ∂N) = ∫ p, f p ^ 2 ∂N := by
    apply integral_congr_ae
    filter_upwards [hN] with p hp
    simp only [hp,integral_dirac,sq]
  rw [hd] at h₁
  simp only [hM,integral_zero_measure,mul_zero,integral_zero,add_zero] at h₂ h₃
  simp only [mul_sub]
  rw [integral_sub (cross_integrable hf hf) (cross_integrable hf hg),
    integral_sub (cross_integrable hg hf) (cross_integrable hg hg)]
  unfold crossRaw at h₁ h₂ h₃
  linear_combination h₁ + h₂ - 2*h₃

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {a : Index}
  {P Q : Measure Ω} {R : Ω → ℝ≥0 → ℝ → ℝ} {r v T : ℝ≥0}
  {G : Set Ω} {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ} {l : ℝ}
  {A B : ℝ≥0∞}

variable [IsProbabilityMeasure P] (D : MarkedPRM a P F)

theorem marked_diagonal :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂D.N ω, (D.N ω).restrict (fibre p.1) = Measure.dirac p := by
  have h0 : intensity a (fibre 0) = 0 := measure_eq_zero_iff_ae_notMem.mpr (no_fixed_time a 0)
  have hz := D.N_null_of_intensity_null (show MeasurableSet (fibre 0) from
    measurableSet_eq_fun measurable_fst measurable_const) h0
  filter_upwards [time_simple D,D.unit_atoms,hz] with ω hs ha hw
  filter_upwards [ha,measure_eq_zero_iff_ae_notMem.mp hw] with p hp ht
  exact time_dirac hp (hs _ (lt_of_le_of_ne bot_le (Ne.symm ht)))

theorem no_diagonal (a : Index) (t : ℝ≥0) : (intensity a).restrict (fibre t) = 0 :=
  Measure.restrict_eq_zero.mpr (measure_eq_zero_iff_ae_notMem.mpr (no_fixed_time a t))

#print axioms cross_diff
#print axioms no_diagonal
#print axioms marked_diagonal
end DotBias6
