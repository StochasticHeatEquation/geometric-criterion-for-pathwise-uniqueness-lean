import MomentPath

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

variable {t : ℝ≥0} {H : ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → ℝ × Ω × ℝ → ℝ} {d : ℝ≥0 → ℝ}

theorem moment_of_reads (hr : ∀ s ≤ t, Reads W (fun ω => H s ω - d s) (B s))
    (hd : Continuous d) {K : ℝ × Ω × ℝ → ℝ} (hi : MemLp K 2 (planeNoise P))
    (hb : ∀ s ≤ t, ∀ z, ‖B s z‖ ≤ K z)
    (hc : ∀ s ≤ t, ∀ᵐ z ∂planeNoise P, ContinuousAt (fun r => B r z) s) :
    MomentPath P t H := by
  let A := Iic t
  let u (s : A) := (reads_moment (hr s s.property)).toLp (H s)
  have hu (s : A) : H s =ᵐ[P] u s := (reads_moment (hr s s.property)).coeFn_toLp.symm
  have hcont : Continuous u := by
    apply continuous_iff_seqContinuous.mpr
    intro q r hq
    have hq' : Tendsto (fun k => (q k).val) atTop (𝓝 r.val) :=
      (continuous_subtypeVal.tendsto r).comp hq
    have hl : Tendsto (fun k => ∫ z, (B (q k) z - B r z)^2 ∂planeNoise P)
        atTop (𝓝 0) := by
      rw [← integral_zero (μ := planeNoise P) (G := ℝ)]
      refine tendsto_integral_of_dominated_convergence (fun z => (K z + K z)^2)
        (fun k => (reads_L2 (reads_sub (hr _ (q k).property) (hr _ r.property))).integrable_sq.aestronglyMeasurable)
        (hi.add hi).integrable_sq ?_ ?_
      · intro k
        apply ae_of_all
        intro z
        rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs,← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
          (add_le_add (hb _ (q k).property z) (hb _ r.property z))) _
      · filter_upwards [hc _ r.property] with z hz
        simpa only [Function.comp_apply,sub_self,zero_pow (by norm_num : 2 ≠ 0)] using
          (((hz.tendsto.comp hq').sub_const (B r z)).pow 2)
    apply tendsto_sq_norm
    have h₁ := (((hd.tendsto r).comp hq').sub_const (d r)).pow 2
    have h₂ := (h₁.const_mul 2).add (hl.const_mul 2)
    simp only [Function.comp_def,sub_self,zero_pow (by norm_num : 2 ≠ 0),mul_zero,add_zero] at h₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
      (fun _ => sq_nonneg _) (fun k => ?_)
    rw [Function.comp_apply,← sq_distance (hu (q k)) (hu r)]
    have h : Reads W (fun ω => (H (q k) ω - H r ω) - (d (q k) - d r))
        (fun z => B (q k) z - B r z) := by
      refine reads_congr (reads_sub (hr _ (q k).property) (hr _ r.property))
        (ae_of_all _ fun ω => ?_) EventuallyEq.rfl
      ring
    exact reads_upper h (ae_of_all _ fun _ => le_rfl) (reads_moment h)
  let v (s : ℝ≥0) := if hs : s ∈ A then u ⟨s,hs⟩ else 0
  refine ⟨v,continuousOn_iff_continuous_domRestrict.mpr ?_, fun s hs => ?_⟩
  · exact hcont.congr (fun s => by simp [restrict,v,s.property])
  · simpa only [v,dite_eq_left (show s ∈ A from hs)] using hu ⟨s,hs⟩

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.moment_of_reads
#print axioms Unified.Theory12.DC30.moment_of_reads
