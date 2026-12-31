import Unified.Theory05.GridTaylor

noncomputable section
namespace Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {τ σ : Ω → WithTop ℝ≥0}

def box (C : ℝ) : Set (ℝ × ℝ) := Icc (-C) C ×ˢ Icc (-C) C

theorem compact (C : ℝ) : IsCompact (box C) := isCompact_Icc.prod isCompact_Icc

theorem majorant {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (C : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a x, |a| ≤ C → |x| ≤ C → |f a x| ≤ L := by
  obtain ⟨L,hL⟩ := (compact C).bddAbove_image hf.abs.continuousOn
  exact ⟨max L 0,le_max_right ..,fun a x ha hx =>
    (hL (mem_image_of_mem _ (show (a,x) ∈ box C from ⟨abs_le.mp ha,abs_le.mp hx⟩))).trans
      (le_max_left ..)⟩

theorem osc_bound {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (C : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ box C, ∀ w ∈ box C,
      |f z.1 z.2 - f w.1 w.2| ≤ L := by
  obtain ⟨L,hL,hb⟩ := majorant hf C
  exact ⟨L+L,add_nonneg hL hL,fun z hz w hw => (abs_sub ..).trans
    (add_le_add (hb _ _ (abs_le.mpr hz.1) (abs_le.mpr hz.2))
      (hb _ _ (abs_le.mpr hw.1) (abs_le.mpr hw.2)))⟩

def remainder (f : RealTest) (a x b y : ℝ) :=
  f.f b y - f.f a x - (f.fx a x * (y-x) + f.fxx a x / 2 * ((y-x)^2 - (b-a))) -
    f.drift a x * (b-a)

theorem mid_box {C u x y : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (-C) C) (hy : y ∈ Icc (-C) C) :
    x + u*(y-x) ∈ Icc (-C) C ∧ |x + u*(y-x) - x| ≤ |y-x| := by
  constructor
  · constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hx.1),mul_nonneg hu.1 (sub_nonneg.mpr hy.1)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hx.2),mul_nonneg hu.1 (sub_nonneg.mpr hy.2)]
  · rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hu.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hu.2

theorem rem_bound (f : RealTest) {C D a x b y : ℝ}
    (hz : (a,x) ∈ box C) (hw : (b,y) ∈ box C) (hab : a ≤ b)
    (hD : 0 ≤ D)
    (ha : ∀ z ∈ box C, |z.1-a| ≤ |b-a| → |z.2-x| ≤ |y-x| → |f.fa z.1 z.2 - f.fa a x| ≤ D)
    (hx : ∀ z ∈ box C, |z.1-a| ≤ |b-a| → |z.2-x| ≤ |y-x| → |f.fxx z.1 z.2 - f.fxx a x| ≤ D) :
    |remainder f a x b y| ≤ D * ((y-x)^2 + (b-a)) := by
  obtain ⟨u,hu,he⟩ := first (f := fun c => f.f c y) (fun c => f.da c y) a b
  obtain ⟨v,hv,hg⟩ := second (f.dx a) (f.dxx a) x y
  obtain ⟨h1,h2⟩ := mid_box hu hz.1 hw.1
  obtain ⟨h3,h4⟩ := mid_box hv hz.2 hw.2
  have h5 := ha (a+u*(b-a),y) ⟨h1,hw.2⟩ h2 le_rfl
  have h6 : |f.fxx a (x+v*(y-x)) - f.fxx a x| ≤ D :=
    hx (a,x+v*(y-x)) ⟨hz.1,h3⟩ (by simp) h4
  have e : remainder f a x b y =
      (f.fa (a+u*(b-a)) y - f.fa a x)*(b-a) +
      (f.fxx a (x+v*(y-x)) - f.fxx a x)/2 * (y-x)^2 := by
    unfold remainder RealTest.drift
    linear_combination he + hg
  rw [e]
  refine (abs_add_le ..).trans ?_
  simp only [abs_mul,abs_div,abs_of_nonneg (sq_nonneg (y-x)),abs_of_nonneg (sub_nonneg.mpr hab),
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [mul_add D,add_comm (D*((y-x)^2))]
  have hh : |f.fxx a (x+v*(y-x)) - f.fxx a x| / 2 ≤ D := by linarith
  exact add_le_add (mul_le_mul_of_nonneg_right h5 (sub_nonneg.mpr hab))
    (mul_le_mul_of_nonneg_right hh (sq_nonneg (y-x)))

#print axioms rem_bound
end Theory05.Walsh.Grid
