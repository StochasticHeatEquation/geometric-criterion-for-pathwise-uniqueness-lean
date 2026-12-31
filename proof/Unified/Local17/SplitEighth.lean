import Unified.Local17.OscillationMean

/-! On the exterior the small first moment is charged to the Hölder
seminorm. On the exceptional set its probability is charged to the
weighted norm. The same 1/8 exponent works in both estimates. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

theorem split_eighth {Ω : Type*} [MeasurableSpace Ω] {p : Measure Ω} [IsProbabilityMeasure p]
    {X Y A : Ω → ℝ} {H d S N B C η : ℝ} {G : Set Ω}
    (hh : 0 < H) (hd : 0 < d) (he : 0 < η) (hs : 0 ≤ S) (hn : 0 ≤ N)
    (ix : Integrable X p) (iy : Integrable Y p) (ia : Integrable A p)
    (nx : ∀ ω, 0 ≤ X ω) (ny : ∀ ω, 0 ≤ Y ω)
    (ex : (∫ ω, X ω ∂p) ≤ B * H)
    (mg : MeasurableSet G) (ey : (∫ ω in G, Y ω ∂p) ≤ η^8 * d)
    (bad : p.real Gᶜ ≤ C * d)
    (fine : ∀ ω, A ω ≤ S * (X ω ^ (1/2:ℝ) * Y ω ^ (1/8:ℝ)))
    (crude : ∀ ω, A ω ≤ 2*N * X ω ^ (1/2:ℝ)) :
    (∫ ω, A ω ∂p) ≤
      (η*(B+2)*S + 2*(B+1+C)*N) * (H ^ (1/2:ℝ) * d ^ (1/8:ℝ)) := by
  have a : (∫ ω in G, A ω ∂p) ≤
      S * (B+1+1) * (H ^ (1/2:ℝ) * (η^8*d) ^ (1/8:ℝ)) := by
    rw [← integral_indicator mg]
    refine mean_eighth hh (mul_pos (pow_pos he 8) hd) hs ix (iy.indicator mg)
      (ia.indicator mg) (ae_of_all _ nx) (ae_of_all _ fun ω => ?_) ex ?_ (ae_of_all _ fun ω => ?_)
    · exact indicator_nonneg (fun x _ => ny x) _
    · rw [integral_indicator mg,one_mul]
      exact ey
    · by_cases h : ω ∈ G
      · rw [indicator_of_mem h,indicator_of_mem h]
        exact fine ω
      rw [indicator_of_notMem h,indicator_of_notMem h,Real.zero_rpow (by norm_num :
        (1/8:ℝ) ≠ 0),mul_zero,mul_zero]
  have b : (∫ ω in Gᶜ, A ω ∂p) ≤
      2*N * (B+1+C) * (H ^ (1/2:ℝ) * d ^ (1/8:ℝ)) := by
    rw [← integral_indicator mg.compl]
    have i : Integrable (Gᶜ.indicator (1 : Ω → ℝ)) p :=
      (integrable_const (1:ℝ)).indicator mg.compl
    refine mean_eighth hh hd (by positivity) ix i (ia.indicator mg.compl)
      (ae_of_all _ nx) (ae_of_all _ fun ω => ?_) ex ?_ (ae_of_all _ fun ω => ?_)
    · exact indicator_nonneg (fun x _ => zero_le_one) _
    · rwa [integral_indicator_one mg.compl]
    · by_cases h : ω ∈ Gᶜ
      · rw [indicator_of_mem h,indicator_of_mem h,Pi.one_apply,Real.one_rpow,mul_one]
        exact crude ω
      rw [indicator_of_notMem h,indicator_of_notMem h,Real.zero_rpow (by norm_num :
        (1/8:ℝ) ≠ 0),mul_zero,mul_zero]
  have e : (η^8*d) ^ (1/8:ℝ) = η * d ^ (1/8:ℝ) := by
    rw [Real.mul_rpow (by positivity) hd.le,← Real.rpow_natCast_mul he.le]
    norm_num
  rw [e] at a
  rw [← integral_add_compl mg ia]
  exact (add_le_add a b).trans_eq (by ring)

end Unified.Local17.Physical

#check Unified.Local17.Physical.split_eighth
#print axioms Unified.Local17.Physical.split_eighth
