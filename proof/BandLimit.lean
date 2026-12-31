import MeshRead
import MomentPath

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

variable {D : SpatialCell} {b : ℝ≥0} {H : ℝ≥0 → Ω → ℝ} {X : Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem MomentPath.bound (h : MomentPath P b H) :
    ∃ C : ℝ, ∀ s ≤ b, ∀ r ≤ b, (∫ ω, (H r ω - H s ω)^2 ∂P) ≤ C := by
  obtain ⟨u,hc,hu⟩ := h
  obtain ⟨C,hC⟩ := (show IsCompact (Iic b) from by rw [← Icc_bot]; exact isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨(C+C)^2,fun s hs r hr => ?_⟩
  rw [sq_distance (hu r hr) (hu s hs)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (add_le_add (hC r hr) (hC s hs))) _

theorem error_rows {f : ℝ × Ω × ℝ → ℝ} (hi : MemLp f 2 (planeNoise P)) :
    Integrable (fun p : ℝ × ℝ => ∫ ω, row f p ω ^ 2 ∂P) ∧
    (∫ z, f z ^ 2 ∂planeNoise P) = ∫ p : ℝ × ℝ, ∫ ω, row f p ω ^ 2 ∂P := by
  have ht : Integrable (fun z : (ℝ × ℝ) × Ω => row f z.1 z.2 ^ 2)
      (volume.prod P) := (scatter_preserves P).integrable_comp_of_integrable hi.integrable_sq
  refine ⟨ht.integral_prod_left,?_⟩
  rw [← (scatter_preserves P).integral_comp']
  exact integral_prod _ ht

theorem mesh_error (h : MomentPath P b H)
    (e : ∀ k, MemLp (fun z => meshBand D b H k z - band D b H z) 2 (planeNoise P)) :
    Tendsto (fun k => ∫ z, (meshBand D b H k z - band D b H z)^2 ∂planeNoise P)
      atTop (𝓝 0) := by
  let B := Ico (0:ℝ) b ×ˢ D.carrier
  obtain ⟨C,hC⟩ := h.bound
  have hB : MeasurableSet B := measurableSet_Ico.prod D.measurable
  have hB' : volume B ≠ ⊤ := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) D.finiteVolume
  have he (k) := error_rows (e k)
  simp only [fun k => (he k).2]
  rw [← integral_zero (μ := (volume : Measure (ℝ × ℝ))) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (B.indicator (fun _ => C))
    (fun k => (he k).1.aestronglyMeasurable) ((integrable_indicator_iff hB).2 (integrableOn_const hB')) ?_ ?_
  · intro k
    apply ae_of_all
    intro p
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
    by_cases hs : p.1 ∈ Ico (0:ℝ) b
    · by_cases hx : p.2 ∈ D.carrier
      · have hr : p.1.toNNReal ≤ b := Real.toNNReal_le_iff_le_coe.mpr hs.2.le
        rw [indicator_of_mem (show p ∈ B from ⟨hs,hx⟩)]
        simp only [row,meshBand,band,before,ite_eq_left hs,indicator_of_mem hx]
        exact hC _ hr _ ((mesh_bracket k _).1.trans hr)
      · have hh : p ∉ B := fun hp => hx hp.2
        simp [hh,row,meshBand,band,before,hs,hx]
    · have hh : p ∉ B := fun hp => hs hp.1
      simp [hh,row,meshBand,band,before,hs]
  · apply ae_of_all
    intro p
    by_cases hs : p.1 ∈ Ico (0:ℝ) b
    · by_cases hx : p.2 ∈ D.carrier
      · have hr : p.1.toNNReal ≤ b := Real.toNNReal_le_iff_le_coe.mpr hs.2.le
        simp only [row,meshBand,band,before,ite_eq_left hs,indicator_of_mem hx]
        exact h.limit hr (fun k => (mesh_bracket k _).1.trans hr) (mesh_limits _).1
      · simp [row,meshBand,band,before,hs,hx]
    · simp [row,meshBand,band,before,hs]

theorem mesh_converges (h : MomentPath P b H) (hm : Adapted F H)
    (hX : Reads W X (band D b H)) :
    TendstoInMeasure P (fun k => meshPay W D H k b) atTop X := by
  have hr (k) := mesh_reads W D hm k b (fun _ hs => h.mem hs)
  have he := mesh_error h (fun k => reads_L2 (reads_sub (hr k) hX))
  refine reads_limit (W := W) (c := fun _ => 0) (d := 0) tendsto_const_nhds ?_ ?_ he
  · simpa only [sub_zero] using hr
  · simpa only [sub_zero] using hX

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.mesh_error
#print axioms Unified.Theory12.DC30.mesh_error
#check Unified.Theory12.DC30.mesh_converges
#print axioms Unified.Theory12.DC30.mesh_converges
