import L14Gap.Spectrum

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
open SHEUnified.Group12
namespace SHEUnified.L14Gap
variable {K : Law} {k b α γ : ℝ}


/-- Restricted Young bound with a tunable normalization.
Only the probability of the event and two unconditional means enter. -/
theorem rare_eighth {Ω : Type*} [MeasurableSpace Ω] {p : Measure Ω} [IsProbabilityMeasure p]
    {X Y A : Ω → ℝ} {H d S B C η : ℝ} {E : Set Ω}
    (hh : 0 < H) (hd : 0 < d) (hs : 0 ≤ S) (he : 0 < η)
    (ix : Integrable X p) (iy : Integrable Y p) (ia : Integrable A p)
    (nx : ∀ ω, 0 ≤ X ω) (ny : ∀ ω, 0 ≤ Y ω)
    (ex : (∫ ω, X ω ∂p) ≤ B * H) (ey : (∫ ω, Y ω ∂p) ≤ C * d)
    (bad : p.real E ≤ η^8)
    (bd : ∀ ω, A ω ≤ S * (X ω ^ (1/2:ℝ) * Y ω ^ (1/8:ℝ))) :
    (∫ ω in E, A ω ∂p) ≤ S * (B+1+C) * η^3 * (H ^ (1/2:ℝ) * d ^ (1/8:ℝ)) := by
  let J := H / η^8
  let v := d / η^8
  have pj : 0 < J := by unfold J; positivity
  have pv : 0 < v := by unfold v; positivity
  let L := J ^ (1/2:ℝ) * v ^ (1/8:ℝ)
  have i : Integrable (fun ω => X ω / J + 1) p := (ix.div_const _).add (integrable_const _)
  have j : Integrable (fun ω => X ω / J + 1 + Y ω / v) p := i.add (iy.div_const _)
  have cmp : (∫ ω in E, A ω ∂p) ≤ ∫ ω in E, (S*L) * (X ω/J + 1 + Y ω/v) ∂p := by
    refine integral_mono ia.integrableOn (j.const_mul _).integrableOn ?_
    intro ω
    dsimp only
    rw [mul_assoc]
    exact (bd ω).trans (mul_le_mul_of_nonneg_left (normalized_eighth (nx ω) (ny ω) pj pv) hs)
  rw [integral_const_mul,integral_add i.integrableOn (iy.div_const _).integrableOn,
    integral_add (ix.div_const _).integrableOn (integrable_const _),setIntegral_const,
    smul_eq_mul,mul_one,integral_div,integral_div] at cmp
  have a : (∫ ω in E, X ω ∂p) / J ≤ B * η^8 := by
    rw [div_le_iff₀ pj]
    exact ((setIntegral_le_integral ix (ae_of_all _ nx)).trans ex).trans_eq
      (by unfold J; field_simp)
  have c : (∫ ω in E, Y ω ∂p) / v ≤ C * η^8 := by
    rw [div_le_iff₀ pv]
    exact ((setIntegral_le_integral iy (ae_of_all _ ny)).trans ey).trans_eq
      (by unfold v; field_simp)
  refine cmp.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add a bad) c)
    (by unfold L; positivity : 0 ≤ S*L)).trans_eq ?_)
  have e : (η^8) ^ (1/2:ℝ) = η^4 := by
    rw [← Real.rpow_natCast_mul he.le,show (↑(8:ℕ):ℝ)*(1/2)=↑(4:ℕ) by norm_num,
      Real.rpow_natCast]
  have f : (η^8) ^ (1/8:ℝ) = η := by
    rw [← Real.rpow_natCast_mul he.le,show (↑(8:ℕ):ℝ)*(1/8)=1 by norm_num,Real.rpow_one]
  unfold L J v
  rw [Real.div_rpow hh.le (by positivity), Real.div_rpow hd.le (by positivity),e,f]
  field_simp

end SHEUnified.L14Gap
end
#print axioms SHEUnified.L14Gap.rare_eighth
