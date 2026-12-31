import Unified.AbsorbedSpectral.Scale
import Mathlib.MeasureTheory.Measure.Portmanteau

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal Unified.JointTransport.Rigidity
namespace Unified.AbsorbedSpectral
open JointTransport.Rigidity
open Theory06.Vague (Chart tests Code code density withinY)
open Local17 Local17.Physical
universe v

variable {Φ : FM → ℝ} {γ c L ε : ℝ} {f : ℝ → ℝ}

def chartGap (H : Code → ℝ) (γ c : ℝ) (f : ℝ → ℝ) (z : Slice) :=
  |H (transformedCode γ f z.1.1)-c*H (transformedCode γ f z.1.2)|

theorem chartGap_cont {H : Code → ℝ} (hH : Continuous H)
    (hg : γ ∈ Ico 0 1) (hf : control f) :
    Continuous (chartGap H γ c f) := by
  have h := hH.comp (transformedCode_cont hg hf)
  exact ((h.comp (continuous_fst.comp continuous_fst)).sub
    (continuous_const.mul (h.comp (continuous_snd.comp continuous_fst)))).abs

def openBad (H : Code → ℝ) (γ c : ℝ) (f : ℝ → ℝ) (L ε : ℝ) : Set Slice :=
  {z | z.2.1 < L ∧ z.2.2 < L ∧ ε < chartGap H γ c f z}

theorem openBad_open {H : Code → ℝ} (hH : Continuous H)
    (hg : γ ∈ Ico 0 1) (hf : control f) :
    IsOpen (openBad H γ c f L ε) :=
  (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).inter
    ((isOpen_lt (continuous_snd.comp continuous_snd) continuous_const).inter
      (isOpen_lt continuous_const (chartGap_cont hH hg hf)))

theorem chartGap_eq (a : chartData Φ) {H : Code → ℝ}
    (hH : ∀ p : Chart L, H p.val = (a L).choose p)
    (hg : γ < 1) (hf : control f) {z : Slice} (hz : z ∈ levels)
    (h1 : z.2.1 ≤ L) (h2 : z.2.2 ≤ L) :
    chartGap H γ c f z =
      |chartValue a (density (Theory06.Vague.transform γ f (read z.1.1))) -
        c*chartValue a (density (Theory06.Vague.transform γ f (read z.1.2)))| := by
  unfold chartGap
  rw [chart_extend_transformed a hH hg hf hz.1 h1,chart_extend_transformed a hH hg hf hz.2 h2]

theorem chart_abs_bound (a : chartData Φ) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : FM, moment μ 128 ≤ L → |Φ μ| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_univ.image ((a L).choose_spec.1.abs)).bddAbove
  refine ⟨max C 0,le_max_right _ _,fun μ hμ => ?_⟩
  have hlev : withinY (μ : Measure ℝ) L := ⟨Theory06.Vague.moment_int μ (by norm_num),hμ⟩
  rw [← chartValue_finite a μ,chartValue_eq a hlev]
  exact (hC (mem_image_of_mem _ (mem_univ _))).trans (le_max_left _ _)

theorem triangle_gap {u v x y b c C e : ℝ}
    (hc : |c| ≤ C) (hC : 0 ≤ C) (he : 0 ≤ e)
    (hx : |u-x| ≤ e) (hy : |v-y| ≤ e) (hxy : |x-b*y| ≤ e)
    (hb : |(b-c)*y| ≤ e) :
    |u-c*v| ≤ (3+C)*e := by
  calc
    _ = |(u-x)+(x-b*y)+((b-c)*y)+c*(y-v)| := by congr 1; ring
    _ ≤ |u-x|+|x-b*y|+|(b-c)*y|+|c*(y-v)| := by
      have h1 := abs_add_le (u-x) (x-b*y)
      have h2 := abs_add_le ((u-x)+(x-b*y)) ((b-c)*y)
      have h3 := abs_add_le ((u-x)+(x-b*y)+((b-c)*y)) (c*(y-v))
      linarith
    _ ≤ e+e+e+C*e := by
      rw [abs_mul c (y-v),abs_sub_comm y v]
      have hh : |c| * |v-y| ≤ C*e := mul_le_mul hc hy (abs_nonneg (v-y)) hC
      linarith
    _ = _ := by ring

end Unified.AbsorbedSpectral
#print axioms Unified.AbsorbedSpectral.openBad_open
#print axioms Unified.AbsorbedSpectral.chartGap_eq
#print axioms Unified.AbsorbedSpectral.triangle_gap
