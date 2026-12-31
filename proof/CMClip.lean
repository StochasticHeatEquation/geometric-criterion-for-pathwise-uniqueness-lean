import CMCollision
import CMWhiteCost

/-! The low-mark deterministic window for the compensator and the
ordinary sample evaluated at a unit atom of the first time. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical Unified.Theory09
variable {a : Index} {c : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F) {h s t : ℝ≥0} {B : Window a}
    {f : Ω × Point → ℝ}

open Unified.Local17.Zoom.Jump (markUnit)
variable {q R : ℝ} {x : ℝ}

def clip {a : Index} (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (f : Ω × Point → ℝ) (v : Ω × Point) : ℝ :=
  if v.2 ∈ (actualBand a s hh x hc).carrier ∧ rank a c (v.2.2.2/markUnit a h) < 1/2 then
    f v else 0

theorem clip_nonneg (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) (hf : ∀ p, 0 ≤ f p) :
    ∀ p, 0 ≤ clip (a:=a) s hh x hc f p := by
  intro p; unfold clip; split
  · exact hf p
  · exact le_rfl

theorem clip_before (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) (f : Ω × Point → ℝ) :
    ∀ ω (p : Point), p.1 ≤ s → clip (a:=a) s hh x hc f (ω,p) = 0 := by
  intro ω p hp
  apply if_neg
  exact fun hv => (not_le_of_gt (lt_add_of_pos_right s (show 0 < h/4 by positivity)))
    (hv.1.1.1.trans hp)

theorem clip_after (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) (f : Ω × Point → ℝ) :
    cutOffAt (s+h/2) (clip (a:=a) s hh x hc f) := by
  intro ω p hp
  exact if_neg (fun hv => hp.not_ge hv.1.1.2)

theorem sample_clip (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (f : Ω × Point → ℝ) (ω : Ω) {p : Point}
    (hp : first (actualBand a s hh x hc) p (D.N ω)) :
    sample D s hh x hc f 0 ω = clip (a:=a) s hh x hc f (ω,p) := by
  by_cases hl : rank a c (p.2.2/markUnit a h) < 1/2
  · rw [sample_eq D s hh x hc _ _ ω hp hl]
    exact (if_pos ⟨hp.2.1,hl⟩).symm
  · rw [sample,if_neg (mt (low_iff s hh x hc hp).mp hl)]
    exact (if_neg (fun e => hl e.2)).symm

theorem shot_section (hp : MarkedPredictable F f) (hi : Integrable f (P.prod (intensity a)))
    (ht : cutOffAt t f) :
    ∀ᵐ ω ∂P, Integrable (fun p => f (ω,p)) (D.N ω) := by
  filter_upwards [D.integrable_N hp (localOne_of_integrable hi) t] with ω hw
  have hi' := hw.integrable_indicator (measurableSet_le measurable_fst measurable_const)
  convert hi' using 1
  funext p
  by_cases h : p.1 ≤ t
  · simp [h]
  · simp [h,ht ω p (lt_of_not_ge h)]

theorem integral_atom_le {p : Point} {ν : Measure Point} {g : Point → ℝ}
    (hp : ν {p} = 1) (hg : ∀ z, 0 ≤ g z) (hi : Integrable g ν) :
    g p ≤ ∫ z, g z ∂ν := by
  have h := setIntegral_le_integral hi (ae_of_all _ hg) (s:={p})
  simpa only [integral_singleton,measureReal_def,hp,ENNReal.toReal_one,one_smul] using h

end DotCM.Gate
#check @DotCM.Gate.clip_nonneg
#print axioms DotCM.Gate.clip_nonneg
#check @DotCM.Gate.clip_before
#print axioms DotCM.Gate.clip_before
#check @DotCM.Gate.clip_after
#print axioms DotCM.Gate.clip_after
#check @DotCM.Gate.sample_clip
#print axioms DotCM.Gate.sample_clip
#check @DotCM.Gate.shot_section
#print axioms DotCM.Gate.shot_section
#check @DotCM.Gate.integral_atom_le
#print axioms DotCM.Gate.integral_atom_le
