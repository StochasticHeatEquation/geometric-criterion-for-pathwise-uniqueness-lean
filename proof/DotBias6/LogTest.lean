import DotBias6.EntropyTest

open Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6


def logF (a z : ℝ) :=
  if a ≤ z then log z else log a + (z-a)/a - (z-a)^2 / (2*a^2)

def logD (a z : ℝ) :=
  if a ≤ z then z⁻¹ else a⁻¹ - (z-a)/a^2

theorem logF_deriv {a : ℝ} (ha : 0 < a) (z : ℝ) :
    HasDerivAt (logF a) (logD a z) z := by
  refine paste_deriv (f:=log) (g:=fun z => log a + (z-a)/a - (z-a)^2/(2*a^2))
    (df:=fun z => z⁻¹) (dg:=fun z => a⁻¹ - (z-a)/a^2)
    ?_ ?_ (by simp) (by simp) z
  · intro x hx
    exact Real.hasDerivAt_log (ha.trans_le hx).ne'
  · intro x
    have h := (hasDerivAt_id' x).sub_const a
    convert ((h.div_const a).const_add (log a)).sub
      ((h.pow 2).div_const (2*a^2)) using 1
    field_simp
    ring

theorem logD_deriv {a : ℝ} (ha : 0 < a) (z : ℝ) :
    HasDerivAt (logD a) (-((max a z)⁻¹)^2) z := by
  rw [show -((max a z)⁻¹)^2 = (if a ≤ z then -(z⁻¹)^2 else -(a⁻¹)^2) by
    split_ifs with h
    · rw [max_eq_right h]
    · rw [max_eq_left (not_le.mp h).le]]
  refine paste_deriv (f:=fun z => z⁻¹) (g:=fun z => a⁻¹ - (z-a)/a^2)
    (df:=fun z => -(z⁻¹)^2) (dg:=fun _ => -(a⁻¹)^2) ?_ ?_ (by simp) rfl z
  · intro x hx
    simpa [one_div, inv_pow, neg_div, Pi.inv_def] using (hasDerivAt_id' x).inv (ha.trans_le hx).ne'
  · intro x
    simpa [one_div,inv_pow] using (((hasDerivAt_id' x).sub_const a).div_const (a^2)).const_sub a⁻¹

def logTest {a : ℝ} (ha : 0 < a) : RealTest where
  f _ x := logF a (1+x)
  fa _ _ := 0
  fx _ x := logD a (1+x)
  fxx _ x := -((max a (1+x))⁻¹)^2
  cont := (continuous_iff_continuousAt.mpr fun z =>
    (logF_deriv ha z).continuousAt).comp (continuous_const.add continuous_snd)
  ca := continuous_const
  cx := (continuous_iff_continuousAt.mpr fun z =>
    (logD_deriv ha z).continuousAt).comp (continuous_const.add continuous_snd)
  cxx := (((continuous_const.max (continuous_const.add continuous_snd)).inv₀
    (fun x => (ha.trans_le (le_max_left ..)).ne')).pow 2).neg
  da _ _ := hasDerivAt_const _ _
  dx _ x := by
    simpa [Function.comp_def] using (logF_deriv ha (1+x)).comp x
      ((hasDerivAt_id' x).const_add 1)
  dxx _ x := by
    simpa [Function.comp_def] using (logD_deriv ha (1+x)).comp x
      ((hasDerivAt_id' x).const_add 1)


theorem log_drift {a : ℝ} (ha : 0 < a) (b x : ℝ) (hx : a ≤ 1+x) :
    (logTest ha).f b x = log (1+x) ∧ (logTest ha).fx b x = (1+x)⁻¹ ∧
    (logTest ha).drift b x = -((1+x)⁻¹)^2/2 := by
  simp only [logTest,RealTest.drift,logF,logD,if_pos hx,max_eq_right hx,zero_add,and_self]

#print axioms logTest
#print axioms log_drift
end DotBias6
