import SHEUnified.R4.LatticeGaussianShift

/-! A deterministic, absolutely continuous change of a Brownian coordinate.
Use the actual R4 mesh with a final partial interval. -/
noncomputable section
open Set Filter MeasureTheory Topology SHEUnified.R4
open scoped NNReal ENNReal
namespace DotCM.Cells
variable {Ω : Type*} {H : ℝ≥0 → Ω → ℝ} {ω : Ω} {c : ℝ → ℝ}

def primitive (c : ℝ → ℝ) (t : ℝ≥0) := ∫ s in (0:ℝ)..t, c s
def meshIntegrand (f : ℝ≥0 → ℝ) (c : ℝ → ℝ) (n : ℕ) (s : ℝ) :=
  f (meshTime n (meshFloor n s.toNNReal)) * c s

theorem mesh_index {n j : ℕ} {x : ℝ} (h1 : (meshTime n j : ℝ) ≤ x)
    (h2 : x < (meshTime n (j+1) : ℝ)) : meshFloor n x.toNNReal = j := by
  have hx := (meshTime n j).coe_nonneg.trans h1
  rw [meshFloor,Real.coe_toNNReal x hx,Nat.floor_eq_iff (by positivity)]
  rw [mesh_coe,div_le_iff₀ (by positivity)] at h1
  rw [mesh_coe,lt_div_iff₀ (by positivity),Nat.cast_add_one] at h2
  exact ⟨h1,h2⟩

theorem mesh_bound {f : ℝ≥0 → ℝ} (hf : Continuous f) (hc : Measurable c)
    {K : ℝ} (hk : ∀ s, ‖c s‖ ≤ K) (b : ℝ≥0) :
    ∃ L : ℝ, ∀ n, Measurable (meshIntegrand f c n) ∧
      ∀ x ∈ Ioc (0:ℝ) (b:ℝ), ‖meshIntegrand f c n x‖ ≤ L := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn : ContinuousOn f (Icc 0 b))
  refine ⟨C*K,fun n => ⟨?_,?_⟩⟩
  · have hm : Measurable (fun s : ℝ => meshFloor n s.toNNReal) :=
      ((measurable_id.real_toNNReal.coe_nnreal_real).mul_const ((n:ℝ)+1)).nat_floor
    exact ((measurable_of_countable (fun j => f (meshTime n j))).comp hm).mul hc
  · intro x hx
    have ht : meshTime n (meshFloor n x.toNNReal) ∈ Icc 0 b :=
      ⟨bot_le,(mesh_bracket n _).1.trans (Real.toNNReal_le_iff_le_coe.mpr hx.2)⟩
    rw [meshIntegrand,norm_mul]
    exact mul_le_mul (hC _ ht) (hk x) (norm_nonneg _) ((norm_nonneg _).trans (hC _ ht))

theorem mesh_interval (f : ℝ≥0 → ℝ) (hc : ∀ a b, IntervalIntegrable c volume a b)
    (n j : ℕ) (b : ℝ≥0) (h1 : meshTime n j ≤ b) (h2 : b ≤ meshTime n (j+1)) :
    f (meshTime n j) * (primitive c b - primitive c (meshTime n j)) =
      ∫ s in (meshTime n j : ℝ)..(b:ℝ), meshIntegrand f c n s := by
  have e : primitive c b - primitive c (meshTime n j) =
      ∫ s in (meshTime n j : ℝ)..(b:ℝ), c s := by
    exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
      (hc 0 (meshTime n j)) (hc (meshTime n j) b)).symm
  rw [e,← intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le
    (NNReal.coe_le_coe.mpr h1),intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr h1),
    ← integral_Ico_eq_integral_Ioc,← integral_Ico_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ico
  intro x hx
  rw [meshIntegrand,mesh_index hx.1 (hx.2.trans_le (NNReal.coe_le_coe.mpr h2))]

theorem mesh_exact (hf : Continuous (fun s => H s ω)) (hc : Measurable c)
    {K : ℝ} (hk : ∀ s, ‖c s‖ ≤ K) (n : ℕ) (t : ℝ≥0) :
    itoApprox H (fun u _ => primitive c u) n t ω =
      ∫ s in Ioc (0:ℝ) (t:ℝ), meshIntegrand (fun u => H u ω) c n s := by
  let f := fun u => H u ω
  let J := meshIntegrand f c n
  have ic (a b : ℝ) : IntervalIntegrable c volume a b :=
    (intervalIntegrable_const (c:=K)).mono_fun' hc.aestronglyMeasurable (ae_of_all _ hk)
  have ii (a b : ℝ≥0) (hab : a ≤ b) : IntervalIntegrable J volume a b := by
    obtain ⟨L,hL⟩ := mesh_bound hf hc hk b
    apply (intervalIntegrable_const (c:=L)).mono_fun' (hL n).1.aestronglyMeasurable
    rw [uIoc_of_le (NNReal.coe_le_coe.mpr hab)]
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    exact (hL n).2 x ⟨a.coe_nonneg.trans_lt hx.1,hx.2⟩
  have isum (k : ℕ) :
      leftSum (meshValues H n) (meshChange (fun u _ => primitive c u) n) k ω =
        ∫ s in (0:ℝ)..(meshTime n k : ℝ), J s := by
    induction k with
    | zero => simp [leftSum,meshTime]
    | succ k ih =>
      have h := mesh_mono n (Nat.le_succ k)
      erw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 _ bot_le) (ii _ _ h)]
      unfold leftSum at ih ⊢
      erw [Finset.sum_range_succ,ih]
      exact congrArg (_ + ·) (mesh_interval f ic n k _ h le_rfl)
  obtain ⟨h1,h2⟩ := mesh_bracket n t
  erw [itoApprox,isum,← intervalIntegral.integral_of_le t.coe_nonneg,
    ← intervalIntegral.integral_add_adjacent_intervals (ii 0 _ bot_le) (ii _ _ h1)]
  exact congrArg (_ + ·) (mesh_interval f ic n _ t h1 h2.le)

theorem ito_deterministic (hf : Continuous (fun s => H s ω)) (hc : Measurable c)
    {K : ℝ} (hk : ∀ s, ‖c s‖ ≤ K) (t : ℝ≥0) :
    Tendsto (fun n => itoApprox H (fun u _ => primitive c u) n t ω) atTop
      (𝓝 (∫ s in (0:ℝ)..t, H s.toNNReal ω * c s)) := by
  obtain ⟨L,hL⟩ := mesh_bound hf hc hk t
  simp_rw [mesh_exact hf hc hk,intervalIntegral.integral_of_le t.coe_nonneg]
  refine tendsto_integral_of_dominated_convergence (fun _ => L)
    (fun n => (hL n).1.aestronglyMeasurable) (integrable_const L) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    exact (hL n).2 x hx
  · exact ae_of_all _ fun s =>
      ((hf.tendsto _).comp (mesh_limits s.toNNReal).1).mul_const (c s)

end DotCM.Cells
#print axioms DotCM.Cells.mesh_exact
#print axioms DotCM.Cells.ito_deterministic
