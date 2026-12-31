import DotBias6.WhiteJoint

open Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

theorem paste_deriv {a : ℝ} {f g df dg : ℝ → ℝ}
    (hf : ∀ z, a ≤ z → HasDerivAt f (df z) z)
    (hg : ∀ z, HasDerivAt g (dg z) z) (he : f a = g a) (hd : df a = dg a) (z : ℝ) :
    HasDerivAt (fun x => if a ≤ x then f x else g x)
      (if a ≤ z then df z else dg z) z := by
  rcases lt_trichotomy a z with h | rfl | h
  · rw [if_pos h.le]
    apply (hf z h.le).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with x hx
    exact if_pos (le_of_lt hx)
  · rw [if_pos le_rfl]
    have hl : HasDerivWithinAt (fun x => if a ≤ x then f x else g x) (df a) (Iic a) a := by
      rw [hd]
      refine (hg a).hasDerivWithinAt.congr (fun x hx => ?_) ?_
      · split_ifs with h
        · exact (show x ≤ a from hx).antisymm h ▸ he
        · rfl
      · rw [if_pos le_rfl,he]
    have hr : HasDerivWithinAt (fun x => if a ≤ x then f x else g x) (df a) (Ici a) a :=
      (hf a le_rfl).hasDerivWithinAt.congr (fun _ hx => if_pos hx) (if_pos le_rfl)
    simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using hl.union hr
  · rw [if_neg h.not_ge]
    apply (hg z).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with x hx
    exact if_neg (not_le_of_gt hx)

def entropyF (a z : ℝ) :=
  if a ≤ z then z * log z else
    a * log a + (1 + log a) * (z-a) + (z-a)^2 / (2*a)

def entropyD (a z : ℝ) :=
  if a ≤ z then 1 + log z else 1 + log a + (z-a)/a

theorem entropyF_deriv {a : ℝ} (ha : 0 < a) (z : ℝ) :
    HasDerivAt (entropyF a) (entropyD a z) z := by
  refine paste_deriv (f:=fun z => z * log z)
    (g:=fun z => a * log a + (1 + log a) * (z-a) + (z-a)^2 / (2*a))
    (df:=fun z => 1 + log z) (dg:=fun z => 1 + log a + (z-a)/a)
    ?_ ?_ (by simp) (by simp) z
  · intro x hx
    have h := (ha.trans_le hx).ne'
    convert (hasDerivAt_id' x).mul (Real.hasDerivAt_log h) using 1
    field_simp
    ring
  · intro x
    have h := (hasDerivAt_id' x).sub_const a
    convert ((h.const_mul (1+log a)).const_add (a * log a)).add
      ((h.pow 2).div_const (2*a)) using 1
    field_simp
    ring

theorem entropyD_deriv {a : ℝ} (ha : 0 < a) (z : ℝ) :
    HasDerivAt (entropyD a) (max a z)⁻¹ z := by
  rw [show (max a z)⁻¹ = (if a ≤ z then z⁻¹ else a⁻¹) by
    split_ifs with h
    · rw [max_eq_right h]
    · rw [max_eq_left (not_le.mp h).le]]
  refine paste_deriv (f:=fun z => 1 + log z) (g:=fun z => 1 + log a + (z-a)/a)
    (df:=fun z => z⁻¹) (dg:=fun _ => a⁻¹) ?_ ?_ (by simp) rfl z
  · intro x hx
    exact (Real.hasDerivAt_log (ha.trans_le hx).ne').const_add _
  · intro x
    simpa [one_div] using (((hasDerivAt_id' x).sub_const a).div_const a).const_add (1+log a)

def entropyTest {a : ℝ} (ha : 0 < a) : RealTest where
  f _ x := entropyF a (1+x)
  fa _ _ := 0
  fx _ x := entropyD a (1+x)
  fxx _ x := (max a (1+x))⁻¹
  cont := (continuous_iff_continuousAt.mpr fun z =>
    (entropyF_deriv ha z).continuousAt).comp (continuous_const.add continuous_snd)
  ca := continuous_const
  cx := (continuous_iff_continuousAt.mpr fun z =>
    (entropyD_deriv ha z).continuousAt).comp (continuous_const.add continuous_snd)
  cxx := (continuous_const.max (continuous_const.add continuous_snd)).inv₀
    (fun x => (ha.trans_le (le_max_left ..)).ne')
  da _ _ := hasDerivAt_const _ _
  dx _ x := by
    simpa [Function.comp_def] using (entropyF_deriv ha (1+x)).comp x
      ((hasDerivAt_id' x).const_add 1)
  dxx _ x := by
    simpa [Function.comp_def] using (entropyD_deriv ha (1+x)).comp x
      ((hasDerivAt_id' x).const_add 1)

theorem entropy_drift {a : ℝ} (ha : 0 < a) (b x : ℝ) (hx : a ≤ 1+x) :
    (entropyTest ha).f b x = (1+x) * log (1+x) ∧
    (entropyTest ha).drift b x = (1+x)⁻¹/2 := by
  simp only [entropyTest,RealTest.drift,entropyF,if_pos hx,max_eq_right hx,zero_add,and_self]

#print axioms entropyTest
#print axioms entropy_drift
end DotBias6
