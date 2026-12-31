import CMBranchGeometry

/-! Deterministic covering of every physical scale by the original
geometric grid. The heat lag on the upper scale is 127 times that
scale. This leaves room for adding the final time increment. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal
namespace DotCM.Mix
variable {b k x C A q : ℝ} {N : ℕ}

theorem locate_scale (_hb : 0 < b) (hb' : b ≤ 1)
    {l : ℝ} (hl : l ∈ Icc (b^N) 1) :
    ∃ i ≤ N, b * b^i ≤ l ∧ l ≤ b^i := by
  induction N with
  | zero =>
    rw [pow_zero] at hl
    exact ⟨0,le_rfl,by simpa using hb'.trans hl.1,by simpa using hl.2⟩
  | succ N ih =>
    by_cases h : b^N ≤ l
    · obtain ⟨i,hi,h1,h2⟩ := ih ⟨h,hl.2⟩
      exact ⟨i,hi.trans (Nat.le_succ _),h1,h2⟩
    · exact ⟨N,Nat.le_succ _,by rw [←pow_succ']; exact hl.1,(not_le.mp h).le⟩

theorem kernel_scale_le (hb : 0 < b) {l u : ℝ} (hu : 0 < u)
    (hl : b*u ≤ l) (hr : l ≤ u) (x : ℝ) :
    heatKernel (100*l) x ≤ 2 / Real.sqrt b * heatKernel (127*u) x := by
  have hp := (mul_pos hb hu).trans_le hl
  have h1 : 0 < 100*l := by positivity
  have h2 : 0 < 127*u := by positivity
  have hn : 100*l ≤ 127*u := by linarith
  have he : Real.exp (-(x^2)/(2*(100*l))) ≤ Real.exp (-(x^2)/(2*(127*u))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by linarith)
  have hd : Real.sqrt b * Real.sqrt (2*Real.pi*(127*u)) ≤
      2 * Real.sqrt (2*Real.pi*(100*l)) := by
    rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,Real.sq_sqrt hb.le,
        Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hl Real.pi_pos.le,
      mul_pos Real.pi_pos hp]
  have hd' : (Real.sqrt (2*Real.pi*(100*l)))⁻¹ ≤
      2 / Real.sqrt b * (Real.sqrt (2*Real.pi*(127*u)))⁻¹ := by
    field_simp
    simpa only [mul_assoc] using hd
  rw [heatKernel,ite_eq_left h1,heatKernel,ite_eq_left h2,← mul_assoc (2 / Real.sqrt b)]
  exact mul_le_mul hd' he (by positivity) (by positivity)

def scaleCap (b k : ℝ) := (2 / Real.sqrt b) / b^k

theorem profile_grid (hb : 0 < b) (hb' : b ≤ 1) (hk : 0 ≤ k)
    (hc : 0 ≤ C) (μ : FiniteMeasure ℝ)
    (grid : ∀ i ≤ N, HeatStart.evolve μ (127 * b^i) x / (b^i)^k ≤ C) :
    μ ∈ profile (b^N) x k (scaleCap b k*C) := by
  intro l hl
  obtain ⟨i,hi,h1,h2⟩ := locate_scale hb hb' hl
  have hu : 0 < b^i := by positivity
  have hp := (mul_pos hb hu).trans_le h1
  have hs := Real.rpow_le_rpow (mul_pos hb hu).le h1 hk
  rw [Real.mul_rpow hb.le hu.le] at hs
  calc
    _ ≤ 2/Real.sqrt b * HeatStart.evolve μ (127*b^i) x := by
      unfold HeatStart.evolve
      rw [←integral_const_mul]
      apply integral_mono (HeatStart.slice_integrable μ (by positivity) x)
        ((HeatStart.slice_integrable μ (by positivity) x).const_mul _)
      exact fun y => kernel_scale_le hb hu h1 h2 _
    _ ≤ 2/Real.sqrt b * (C*(b^i)^k) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp (grid i hi)) (by positivity)
    _ = scaleCap b k * C * (b^k*(b^i)^k) := by unfold scaleCap; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by unfold scaleCap; positivity)

def probe (x k l t : ℝ) (μ : FiniteMeasure ℝ) :=
  HeatStart.evolve μ (127*l+t) x / l^k

def relativeHeat (x k l h : ℝ) (μ ν : FiniteMeasure ℝ) :=
  let m := probe x k l h μ
  |probe x k l 0 ν - m| / (1+m)

def gridStart (x k b C : ℝ) (N : ℕ) (μ : FiniteMeasure ℝ) : Prop :=
  ∀ i ≤ N, probe x k (b^i) (b^N) μ ≤ C

def profileCost (b k C : ℝ) := scaleCap b k * (1+2*C)

theorem one_grid_bound (hb : 0 < b) (hc : 0 ≤ C)
    {μ ν : FiniteMeasure ℝ} (hm : gridStart x k b C N μ) (i : ℕ) (hi : i ≤ N) :
    probe x k (b^i) 0 ν ≤
      (1+2*C) * max 1 (relativeHeat x k (b^i) (b^N) μ ν) := by
  let m := probe x k (b^i) (b^N) μ
  let d := probe x k (b^i) 0 ν
  have hn : 0 ≤ m := div_nonneg (HeatStart.nonneg _ _ _) (by positivity)
  have h0 : m ≤ C := hm i hi
  let a := max 1 (relativeHeat x k (b^i) (b^N) μ ν)
  have ha : 1 ≤ a := le_max_left _ _
  have hr : |d-m| / (1+m) ≤ a := le_max_right _ _
  have hx := (le_abs_self _).trans ((div_le_iff₀ (by positivity)).mp hr)
  change d ≤ (1+2*C)*a
  nlinarith [mul_le_mul_of_nonneg_right h0 (zero_le_one.trans ha)]

end DotCM.Mix
#check @DotCM.Mix.locate_scale
#print axioms DotCM.Mix.locate_scale
#check @DotCM.Mix.kernel_scale_le
#print axioms DotCM.Mix.kernel_scale_le
#check @DotCM.Mix.profile_grid
#print axioms DotCM.Mix.profile_grid
#check @DotCM.Mix.one_grid_bound
#print axioms DotCM.Mix.one_grid_bound
