import Unified.PoissonPredictable
import Unified.Theory12.SpaceTime

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

omit [IsProbabilityMeasure P] in
theorem common_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Submodule ℝ (Lp ℝ 2 μ)} (J : S →ₗᵢ[ℝ] Lp ℝ 2 P)
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hs : hf.toLp f ∈ S) (ht : hg.toLp g ∈ S) :
    ‖J ⟨hf.toLp f, hs⟩ - J ⟨hg.toLp g, ht⟩‖ ^ 2 = ∫ z, (f z - g z)^2 ∂μ := by
  rw [← map_sub, J.norm_map]
  change ‖hf.toLp _ - hg.toLp _‖^2 = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← MemLp.toLp_sub]
  apply integral_congr_ae
  filter_upwards [(hf.sub hg).coeFn_toLp] with z hz
  simp [hz, sq]

theorem marked_difference (D : Stable.MarkedPRM a P F) {f g : Ω × Stable.Point → ℝ}
    (h : Stable.MarkedPredictable F f) (k : Stable.MarkedPredictable F g)
    (hf : MemLp f 2 (P.prod (Stable.intensity a)))
    (hg : MemLp g 2 (P.prod (Stable.intensity a))) :
    ‖D.predictableIntegral h hf - D.predictableIntegral k hg‖ ^ 2 =
      ∫ z, (f z - g z)^2 ∂P.prod (Stable.intensity a) :=
  common_sq D.integralL2 hf hg (h.mem_closure hf) (k.mem_closure hg)

theorem white_difference (W : WhiteNoise P F) {f g : ℝ≥0 → Ω → ℝ → ℝ}
    (h : PredictableField F f) (k : PredictableField F g)
    (hf : MemLp (zeroExtendField f) 2 (volume.prod (P.prod volume)))
    (hg : MemLp (zeroExtendField g) 2 (volume.prod (P.prod volume))) :
    ‖Real.sqrt 2 • predictableIntegral W h hf - Real.sqrt 2 • predictableIntegral W k hg‖ ^ 2 =
      2 * ∫ z, (zeroExtendField f z - zeroExtendField g z)^2 ∂volume.prod (P.prod volume) := by
  rw [← smul_sub, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact congrArg (fun r : ℝ => 2 * r)
    (common_sq (closureIntegral W) hf hg (h.mem_closure hf) (k.mem_closure hg))

end Unified.Theory12
