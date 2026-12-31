import Unified.Local17.ExteriorHeat

/-! The enlarged probe reads the ordered difference at pullback
variance 1+255b. There is no change of the initial cost. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

variable {K : Law} {k b : ℝ} {μ ν : FM}
    {Ω : Type*} [MeasurableSpace Ω] {p : Measure Ω} {U V' : Ω → FM}

theorem outer_mean (z : scaling K k) (one : unitMean K)
    (ini : ∀ μ, K 0 μ = Measure.dirac μ) (hb : b ∈ Ioo (0:ℝ) (1/16))
    (mu : Measurable U) (u : p.map U = full K k b μ) :
    Integrable (fun ω => moment (U ω) 256) p ∧
    (∫ ω, moment (U ω) 256 ∂p) = b ^ (-k) * moment μ (1+255*b) := by
  have hd : (0:ℝ)<256 := by norm_num
  have m := mean_of_unit z one ini (1-b).toNNReal (mul_pos hb.1 hd) μ
  unfold meanAt at m
  rw [Real.coe_toNNReal _ (by linarith [hb.2] : 0 ≤ 1-b),show 1-b+b*256=1+255*b by ring] at m
  have mg := moment_meas hd
  have e : Integrable (fun ξ => moment ξ 256) (full K k b μ) ∧
      (∫ ξ, moment ξ 256 ∂full K k b μ) = b ^ (-k) * moment μ (1+255*b) := by
    rw [full,Kernel.map_apply _ (focus_meas _ _ _),
      integrable_map_measure mg.aestronglyMeasurable (focus_meas _ _ _).aemeasurable,
      integral_map (focus_meas _ _ _).aemeasurable mg.aestronglyMeasurable]
    simp only [Function.comp_def,focus_probe hb.1 hd,integral_const_mul,m.2]
    exact ⟨m.1.const_mul _,trivial⟩
  rw [← u,integrable_map_measure mg.aestronglyMeasurable mu.aemeasurable,integral_map mu.aemeasurable mg.aestronglyMeasurable] at e
  exact e

theorem outer_distance (z : scaling K k) (one : unitMean K)
    (ini : ∀ μ, K 0 μ = Measure.dirac μ) (hb : b ∈ Ioo (0:ℝ) (1/16))
    (mu : Measurable U) (mv : Measurable V') (u : p.map U = full K k b μ)
    (v : p.map V' = full K k b ν) (pair : (ν : Measure ℝ) ≤ (μ : Measure ℝ))
    (ord : ∀ᵐ ω ∂p, (V' ω : Measure ℝ) ≤ (U ω : Measure ℝ)) :
    let d := fun ω => moment (variation (U ω) (V' ω)) 256
    Integrable d p ∧ (∫ ω, d ω ∂p) ≤ b ^ (-k) * Real.sqrt 128 * gap μ ν := by
  obtain ⟨i,a⟩ := outer_mean z one ini hb mu u
  obtain ⟨j,c⟩ := outer_mean z one ini hb mv v
  have e : (fun ω => moment (variation (U ω) (V' ω)) 256) =ᵐ[p]
      fun ω => moment (U ω) 256 - moment (V' ω) 256 :=
    ord.mono fun _ h => ordered_variation h (by norm_num)
  have ht : 1+255*b ∈ Icc (1:ℝ) 128 := ⟨by linarith [hb.1],by linarith [hb.2]⟩
  refine ⟨(i.sub j).congr e.symm,?_⟩
  rw [integral_congr_ae e,integral_sub i j,a,c,← mul_sub,
    ← ordered_variation pair (zero_lt_one.trans_le ht.1),mul_assoc]
  exact mul_le_mul_of_nonneg_left (wide_time ht _) (Real.rpow_nonneg hb.1.le _)

end Unified.Local17.Physical

#check Unified.Local17.Physical.outer_mean
#print axioms Unified.Local17.Physical.outer_mean
#check Unified.Local17.Physical.outer_distance
#print axioms Unified.Local17.Physical.outer_distance
