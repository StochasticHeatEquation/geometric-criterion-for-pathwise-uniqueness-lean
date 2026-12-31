import Group12Main.WeakSpectral

/- Cauchy's inequality on a rare event needs only a quarter power
   of the initial weighted distance. The target exponent remains 1/8. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.L14Gap

theorem split_bound {x h d : ℝ} (hx : 0 ≤ x) (hh : 0 < h) (hd : 0 < d) :
    x ^ (1/2:ℝ) ≤ (d / h) * x + h / d := by
  rw [← Real.sqrt_eq_rpow]
  apply (mul_le_mul_iff_left₀ (mul_pos hh hd)).mp
  field_simp
  nlinarith [sq_nonneg (h - d * Real.sqrt x), Real.sq_sqrt hx,
    mul_nonneg (mul_nonneg hh.le hd.le) (Real.sqrt_nonneg x),
    congrArg (fun a : ℝ => d^2 * a) (Real.sq_sqrt hx)]

theorem bad_estimate {Ω : Type*} [MeasurableSpace Ω] {p : Measure Ω} [IsProbabilityMeasure p]
    {X A : Ω → ℝ} {H d N B C : ℝ} {E : Set Ω}
    (hh : 0 < H) (hd : 0 < d) (hn : 0 ≤ N)
    (ix : Integrable X p) (ia : Integrable A p) (nx : ∀ ω, 0 ≤ X ω)
    (ex : (∫ ω, X ω ∂p) ≤ B * H)
    (bad : p.real E ≤ C * d ^ (1/4:ℝ))
    (crude : ∀ ω, A ω ≤ 2*N * X ω ^ (1/2:ℝ)) :
    (∫ ω in E, A ω ∂p) ≤ 2*N * (B+1+C) * (H ^ (1/2:ℝ) * d ^ (1/8:ℝ)) := by
  let a := H ^ (1/2:ℝ)
  let t := d ^ (1/8:ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hh _
  have ht : 0 < t := Real.rpow_pos_of_pos hd _
  have a2 : a^2 = H := by
    unfold a
    rw [← Real.sqrt_eq_rpow,Real.sq_sqrt hh.le]
  have t2 : t^2 = d ^ (1/4:ℝ) := by
    unfold t
    rw [← Real.rpow_mul_natCast hd.le]
    norm_num
  have ll : (∫ ω in E, X ω ∂p) ≤ B * H :=
    (setIntegral_le_integral ix (.of_forall nx)).trans ex
  have le : (∫ ω in E, (t/a)*X ω + a/t ∂p) ≤ (B+1+C) * (a*t) := by
    rw [integral_add (ix.integrableOn.const_mul _) (integrable_const _),
      integral_const_mul,setIntegral_const,smul_eq_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left ll (div_pos ht ha).le)
      (mul_le_mul_of_nonneg_right bad (div_pos ha ht).le)).trans ?_
    rw [← a2, ← t2]
    field_simp
    linarith
  refine le_trans (b := ∫ ω in E, 2*N*((t/a)*X ω + a/t) ∂p) ?_ ?_
  · refine integral_mono ia.integrableOn
      (((ix.integrableOn.const_mul _).add (integrable_const _)).const_mul _) fun ω => ?_
    exact (crude ω).trans (mul_le_mul_of_nonneg_left (split_bound (nx ω) ha ht) (by positivity))
  rw [integral_const_mul,mul_assoc (2*N)]
  exact mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 2*N)

theorem split_quarter {Ω : Type*} [MeasurableSpace Ω] {p : Measure Ω} [IsProbabilityMeasure p]
    {X Y A : Ω → ℝ} {H d S N B C η : ℝ} {G : Set Ω}
    (hh : 0 < H) (hd : 0 < d) (he : 0 < η) (hs : 0 ≤ S) (hn : 0 ≤ N)
    (ix : Integrable X p) (iy : Integrable Y p) (ia : Integrable A p)
    (nx : ∀ ω, 0 ≤ X ω) (ny : ∀ ω, 0 ≤ Y ω)
    (ex : (∫ ω, X ω ∂p) ≤ B * H)
    (mg : MeasurableSet G) (ey : (∫ ω in G, Y ω ∂p) ≤ η^8 * d)
    (bad : p.real Gᶜ ≤ C * d ^ (1/4:ℝ))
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
    exact bad_estimate hh hd hn ix ia nx ex bad crude
  have e : (η^8*d) ^ (1/8:ℝ) = η * d ^ (1/8:ℝ) := by
    rw [Real.mul_rpow (by positivity) hd.le,← Real.rpow_natCast_mul he.le]
    norm_num
  rw [e] at a
  rw [← integral_add_compl mg ia]
  exact (add_le_add a b).trans_eq (by ring)


end SHEUnified.L14Gap
end
#print axioms SHEUnified.L14Gap.split_quarter
