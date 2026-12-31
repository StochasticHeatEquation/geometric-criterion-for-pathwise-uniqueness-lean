import Unified.Local17.WindowTail

/-! A normalized Young bound for the weighted 1/8 modulus. It only
uses first moments. Taking D to be the indicator of a survival event
gives the estimate for the exceptional part of a coupling as well. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

theorem young_eighth {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (1/2:ℝ) * y ^ (1/8:ℝ) ≤ x + 1 + y := by
  have a : (x ^ (1/2:ℝ))^2 = x := by
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  have c : (y ^ (1/8:ℝ))^2 ≤ 1+y := by
    rw [← Real.rpow_mul_natCast hy,show (1/8:ℝ)*↑(2:ℕ)=1/4 by norm_num]
    rcases le_total y 1 with u|u
    · exact (Real.rpow_le_one hy u (by norm_num : (0:ℝ) ≤ 1/4)).trans
        (le_add_of_nonneg_right hy)
    · exact ((Real.rpow_le_rpow_of_exponent_le u (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _)).trans (le_add_of_nonneg_left zero_le_one)
  nlinarith [sq_nonneg (x ^ (1/2:ℝ) - y ^ (1/8:ℝ))]

theorem normalized_eighth {x y H d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh : 0 < H) (hd : 0 < d) :
    x ^ (1/2:ℝ) * y ^ (1/8:ℝ) ≤
      (H ^ (1/2:ℝ) * d ^ (1/8:ℝ)) * (x/H + 1 + y/d) := by
  have a := young_eighth (div_nonneg hx hh.le) (div_nonneg hy hd.le)
  rw [Real.div_rpow hx hh.le,Real.div_rpow hy hd.le,div_mul_div_comm] at a
  exact (div_le_iff₀' (by positivity)).mp a

theorem mean_eighth {Ω : Type*} [MeasurableSpace Ω] {p : Measure Ω} [IsProbabilityMeasure p]
    {X Y A : Ω → ℝ} {H d S B C : ℝ} (hh : 0 < H) (hd : 0 < d) (hs : 0 ≤ S)
    (ix : Integrable X p) (iy : Integrable Y p) (ia : Integrable A p)
    (nx : ∀ᵐ ω ∂p, 0 ≤ X ω) (ny : ∀ᵐ ω ∂p, 0 ≤ Y ω)
    (ex : (∫ ω, X ω ∂p) ≤ B * H) (ey : (∫ ω, Y ω ∂p) ≤ C * d)
    (bd : ∀ᵐ ω ∂p, A ω ≤ S * (X ω ^ (1/2:ℝ) * Y ω ^ (1/8:ℝ))) :
    (∫ ω, A ω ∂p) ≤ S * (B+1+C) * (H ^ (1/2:ℝ) * d ^ (1/8:ℝ)) := by
  let L := H ^ (1/2:ℝ) * d ^ (1/8:ℝ)
  have i : Integrable (fun ω => X ω / H + 1) p := (ix.div_const _).add (integrable_const _)
  have j : Integrable (fun ω => X ω / H + 1 + Y ω / d) p := i.add (iy.div_const _)
  have cmp : (∫ ω, A ω ∂p) ≤ ∫ ω, (S*L) * (X ω/H + 1 + Y ω/d) ∂p := by
    refine integral_mono_ae ia (j.const_mul _) ?_
    filter_upwards [nx,ny,bd] with ω x y a
    rw [mul_assoc]
    exact a.trans (mul_le_mul_of_nonneg_left (normalized_eighth x y hh hd) hs)
  rw [integral_const_mul,integral_add i (iy.div_const _),
    integral_add (ix.div_const _) (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_div,integral_div] at cmp
  refine cmp.trans ?_
  rw [mul_right_comm S (B+1+C)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add ((div_le_iff₀ hh).mpr ex) le_rfl) ((div_le_iff₀ hd).mpr ey))
    (by unfold L; positivity)

end Unified.Local17.Physical

#check Unified.Local17.Physical.young_eighth
#print axioms Unified.Local17.Physical.young_eighth
#check Unified.Local17.Physical.normalized_eighth
#print axioms Unified.Local17.Physical.normalized_eighth
#check Unified.Local17.Physical.mean_eighth
#print axioms Unified.Local17.Physical.mean_eighth
