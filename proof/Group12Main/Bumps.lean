import Group12Main.LaplaceCore
import Group12Main.DyadicCore
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group12.Slice

variable {r η R δ B : ℝ} {x : ℝ}
theorem tiny_bump (pr : 0 < r) (x : ℝ) :
    ∃ f : ℝ →ᵇ ℝ, (∀ y, 0 ≤ f y) ∧ Integrable f ∧ normBound f ∧
      0 < (∫ y, f y) ∧ (∀ y, f y ≤ 1) ∧ (∀ y, f y ≠ 0 → dist y x < r) := by
  let f : ℝ →ᵇ ℝ := .ofNormedAddCommGroup
    (fun y => (thickenedIndicator pr {x} y : ℝ))
    (NNReal.continuous_coe.comp (thickenedIndicator _ _).continuous)
    1 (fun y => by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact NNReal.coe_le_coe.mpr (thickenedIndicator_le_one _ _ _))
  have h (y : ℝ) : f y ≠ 0 → dist y x < r := by
    intro ne
    by_contra no
    have z := thickenedIndicator_zero pr {x} (x := y)
      (by rw [Metric.thickening_singleton]; exact no)
    exact ne (by change (thickenedIndicator pr {x} y : ℝ) = 0; rw [z]; rfl)
  have c : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall x r) (fun y hy => (h y hy).le)
  have pos (y) : 0 ≤ f y := NNReal.coe_nonneg _
  have fi : Integrable f := f.continuous.integrable_of_hasCompactSupport c
  have fx : f x = 1 := by
    change (thickenedIndicator pr {x} x : ℝ) = 1
    rw [thickenedIndicator_one pr _ (mem_singleton x)]
    rfl
  refine ⟨f,pos,fi,interval_lip pr _,?_,fun y => NNReal.coe_le_coe.mpr
    (thickenedIndicator_le_one pr {x} y),h⟩
  apply (integral_pos_iff_support_of_nonneg pos fi).2
  exact f.continuous.isOpen_support.measure_pos _ ⟨x,by
    change f x ≠ 0; rw [fx]; norm_num⟩

theorem exponential_lower {a b : ℝ} (ha : a ≤ B) (hb : b ≤ B) :
    Real.exp (-B) * |a-b| ≤ |Real.exp (-a)-Real.exp (-b)| := by
  have pair (u v : ℝ) (hu : u ≤ B) (hv : v ≤ u) :
      Real.exp (-B) * (u-v) ≤ Real.exp (-v) - Real.exp (-u) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u-v)) (Real.exp_pos (-u)).le
    rw [← Real.exp_add,show -u+(u-v) = -v by ring] at h
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hu))
      (sub_nonneg.mpr hv)).trans (by linarith)
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm (Real.exp _)]
    exact (pair a b ha h).trans (le_abs_self _)
  rw [abs_sub_comm a,abs_of_nonneg (sub_nonneg.mpr h)]
  exact (pair b a hb h).trans (le_abs_self _)

def Calm (R δ η : ℝ) (u : ℝ → ℝ≥0) :=
  Continuous u ∧ ∀ x ∈ Icc (-(R+1)) (R+1), ∀ z ∈ Icc (-(R+1)) (R+1),
     dist x z < δ → |(u x:ℝ) - (u z:ℝ)| ≤ η

theorem bump_read {f : ℝ →ᵇ ℝ} (fp : ∀ y, 0 ≤ f y) (fi : Integrable f)
    (h : ∀ y, f y ≠ 0 → dist y x < r)
    {u : ℝ → ℝ≥0} (c : Calm R δ η u) (_p : 0 < η)
    (xr : x ∈ Icc (-R) R) (r1 : r ≤ 1) (rd : r + r ≤ δ)
    {z : ℝ} (nz : dist z x < r) :
    let M := volume.withDensity (fun y => (u y : ℝ≥0∞))
    |(∫ y, f y ∂M) - (u z:ℝ) * (∫ y, f y)| ≤ η * (∫ y, f y) := by
  have sub (y : ℝ) (hy : dist y x < r) : y ∈ Icc (-(R+1)) (R+1) := by
    rw [Real.dist_eq,abs_lt] at hy
    constructor <;> linarith [xr.1,xr.2,hy.1,hy.2]
  dsimp only
  rw [integral_withDensity_eq_integral_smul c.1.measurable]
  have hz : Integrable (fun y => (u y:ℝ) * f y) := by
    obtain ⟨D,b⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
      (NNReal.continuous_coe.comp c.1).continuousOn
    refine (fi.norm.const_mul D).mono'
      (((NNReal.continuous_coe.comp c.1).mul f.continuous).aestronglyMeasurable) ?_
    filter_upwards with y
    rw [norm_mul]
    by_cases e : f y = 0
    · simp [e]
    exact mul_le_mul_of_nonneg_right (b y (h y e).le) (norm_nonneg _)
  simp only [NNReal.smul_def,smul_eq_mul]
  rw [← integral_const_mul,← integral_sub hz (fi.const_mul _),← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (hz.sub (fi.const_mul _)).abs (fi.const_mul _) ?_)
  intro y
  dsimp only
  rw [← sub_mul,abs_mul,abs_of_nonneg (fp y)]
  by_cases e : f y = 0
  · simp [e]
  have ey := h y e
  exact mul_le_mul_of_nonneg_right (c.2 y (sub y ey) z (sub z nz)
    ((dist_triangle _ x _).trans_lt ((add_lt_add ey (by rw [dist_comm]; exact nz)).trans_le rd))) (fp y)


lemma read_difference {a b u v M : ℝ} (pm : 0 < M) (pa : a ≤ B) (pb : b ≤ B)
    (ca : |a-u*M| ≤ η*M) (cb : |b-v*M| ≤ η*M)
    (close : |Real.exp (-a)-Real.exp (-b)| < Real.exp (-B)*(η*M)) :
    |u-v| ≤ 3*η := by
  have t := lt_of_mul_lt_mul_left ((exponential_lower pa pb).trans_lt close)
    (Real.exp_pos (-B)).le
  apply le_of_mul_le_mul_right _ pm
  rw [abs_sub_comm a] at ca
  rw [← abs_of_pos pm,← abs_mul,abs_of_pos pm,sub_mul]
  exact ((abs_sub_le _ a _).trans
    (add_le_add ca ((abs_sub_le _ b _).trans (add_le_add t.le cb)))).trans_eq (by ring)

theorem finite_bumps (pd : 0 < δ) (pe : 0 < η) (R B : ℝ) :
    ∃ (I : Type) (_ : Fintype I) (f : I → ℝ →ᵇ ℝ) (d : ℝ),
      0 < d ∧ (∀ i, (∀ y, 0 ≤ f i y) ∧ Integrable (f i) ∧ normBound (f i)) ∧
      ∀ (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
        (u v : ℝ → ℝ≥0), Calm R δ η u → Calm R δ η v →
        μ = volume.withDensity (fun x => (u x : ℝ≥0∞)) →
        ν = volume.withDensity (fun x => (v x : ℝ≥0∞)) →
        μ.real univ ≤ B → ν.real univ ≤ B →
        (∀ i, |Real.exp (-(∫ x, f i x ∂μ)) - Real.exp (-(∫ x, f i x ∂ν))| < d) →
        ∀ z ∈ Icc (-R) R, |(u z:ℝ)-(v z:ℝ)| ≤ 3*η := by
  classical
  let r := min 1 (δ/2)
  have pr : 0 < r := by unfold r; positivity
  have r1 : r ≤ 1 := min_le_left _ _
  have rd : r+r ≤ δ := by linarith [show r ≤ δ/2 from min_le_right _ _]
  choose f p i l m b h using tiny_bump pr
  let E := Icc (-R) R
  obtain ⟨t,ht⟩ := (isCompact_Icc (a := -R) (b := R)).elim_finite_subcover
    (fun x : E => Metric.ball x.val r) (fun _ => Metric.isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self pr⟩)
  let g (j : t) := f j.val.val
  have bound : ∀ᶠ d : ℝ in 𝓝 0, ∀ j : t, d < Real.exp (-B)*(η*(∫ x, g j x)) :=
    eventually_all.mpr fun j => gt_mem_nhds (mul_pos (Real.exp_pos _) (mul_pos pe (m _)))
  obtain ⟨d,hp,hd⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
    (bound.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨↥t,inferInstance,g,d,hp,fun j => ⟨p _,i _,l _⟩,?_⟩
  intro μ ν im iv u v cu cv eu ev bu bv close z hz
  obtain ⟨x,hx,nz⟩ := mem_iUnion₂.mp (ht hz)
  have cap (q : Measure ℝ) [IsFiniteMeasure q] (cq : q.real univ ≤ B) :
      (∫ y, f x.val y ∂q) ≤ B := by
    have iq : Integrable (f x.val) q := Integrable.of_bound
      (f x.val).continuous.aestronglyMeasurable ‖f x.val‖ (ae_of_all _ (f x.val).norm_coe_le_norm)
    refine (integral_mono iq (integrable_const (1:ℝ)) (b _)).trans ?_
    rw [integral_const,smul_eq_mul,mul_one]
    exact cq
  refine read_difference (m x.val) (cap μ bu) (cap ν bv) ?_ ?_
    ((close ⟨x,hx⟩).trans (hd ⟨x,hx⟩))
  · rw [eu]
    exact bump_read (p _) (i _) (h _) cu pe x.property r1 rd (Metric.mem_ball.mp nz)
  rw [ev]
  exact bump_read (p _) (i _) (h _) cv pe x.property r1 rd (Metric.mem_ball.mp nz)

end SHEUnified.Group12.Slice
end

#check SHEUnified.Group12.Slice.tiny_bump
#print axioms SHEUnified.Group12.Slice.tiny_bump
#check SHEUnified.Group12.Slice.exponential_lower
#print axioms SHEUnified.Group12.Slice.exponential_lower
#check SHEUnified.Group12.Slice.bump_read
#print axioms SHEUnified.Group12.Slice.bump_read
#check SHEUnified.Group12.Slice.read_difference
#print axioms SHEUnified.Group12.Slice.read_difference
#check SHEUnified.Group12.Slice.finite_bumps
#print axioms SHEUnified.Group12.Slice.finite_bumps
