import DotBias6.LogTest
open Theory05.Walsh Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6.LogGrid
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q U b V c : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {C D a : ℝ} {x y : Ω → ℝ}


structure Centered (F : Filtration ℝ≥0 m) (P : Measure Ω)
    (s t : ℝ≥0) (x : Ω → ℝ) : Prop where
  meas : Measurable[F t] x
  bdd : ∃ K, ∀ᵐ ω ∂P, |x ω| ≤ K
  van : ∀ {z : Ω → ℝ} {K : ℝ}, Measurable[F s] z → (∀ᵐ ω ∂P, |z ω| ≤ K) →
    Integrable (fun ω => z ω * x ω) P ∧ (∫ ω, z ω * x ω ∂P) = 0

variable [IsProbabilityMeasure P]

theorem Centered.lp (h : Centered F P s t x) : MemLp x 2 P := by
  obtain ⟨K,hK⟩ := h.bdd
  exact MemLp.of_bound ((h.meas.mono (F.le _) le_rfl).aestronglyMeasurable) K
    (by simpa only [Real.norm_eq_abs] using hK)

omit [IsProbabilityMeasure P] in
theorem Centered.sub (h : Centered F P s t x) (g : Centered F P s t y) :
    Centered F P s t (fun ω => x ω - y ω) := by
  obtain ⟨K,hK⟩ := h.bdd
  obtain ⟨L,hL⟩ := g.bdd
  refine ⟨h.meas.sub g.meas,⟨K+L,?_⟩,?_⟩
  · filter_upwards [hK,hL] with ω u v using (abs_sub ..).trans (add_le_add u v)
  · intro z B hz hb
    obtain ⟨hi,he⟩ := h.van hz hb
    obtain ⟨hj,hf⟩ := g.van hz hb
    simp only [mul_sub]
    exact ⟨hi.sub hj,by rw [integral_sub hi hj,he,hf,sub_zero]⟩

omit [IsProbabilityMeasure P] in
theorem Centered.mul (h : Centered F P s t x) (hst : s ≤ t)
    (hy : Measurable[F s] y) (hb : ∀ᵐ ω ∂P, |y ω| ≤ D) :
    Centered F P s t (fun ω => y ω * x ω) := by
  obtain ⟨K,hK⟩ := h.bdd
  refine ⟨(hy.mono (F.mono hst) le_rfl).mul h.meas,⟨D*K,?_⟩,?_⟩
  · filter_upwards [hb,hK] with ω u v
    rw [abs_mul]; exact mul_le_mul u v (abs_nonneg _) ((abs_nonneg _).trans u)
  · intro z B hz hc
    simp only [← mul_assoc]
    refine h.van (K:=B*D) (hz.mul hy) ?_
    filter_upwards [hc,hb] with ω u v
    rw [abs_mul]; exact mul_le_mul u v (abs_nonneg _) ((abs_nonneg _).trans u)

theorem delta (h : Bounded X q F P C) (hst : s ≤ t) :
    Centered F P s t (diff X s t) := by
  refine ⟨(h.hx.1 t).measurable.sub ((h.hx.1 s).measurable.mono (F.mono hst) le_rfl),
    ⟨C+C,?_⟩,?_⟩
  · filter_upwards [h.paths] with ω hw
    exact (abs_sub ..).trans (add_le_add (hw.2.2.2 t).1 (hw.2.2.2 s).1)
  · intro z K hz hb
    obtain ⟨hi,he⟩ := center h.hx hst hz hb
    exact ⟨hi,by simpa only [setIntegral_univ] using he univ MeasurableSet.univ⟩

theorem error (h : Bounded X q F P C) (hst : s ≤ t) :
    Centered F P s t (err X q s t) := by
  refine ⟨err_meas h hst,⟨_,err_bound h s t⟩,?_⟩
  intro z K hz hb
  obtain ⟨hi,he⟩ := residual_center h hst hz hb
  exact ⟨hi,by simpa only [setIntegral_univ] using he univ MeasurableSet.univ⟩

theorem rows {p : ℕ → ℝ≥0} (hp : Monotone p) {n : ℕ} {w : ℕ → Ω → ℝ}
    (hw : ∀ i, Centered F P (p i) (p (i+1)) (w i)) :
    MemLp (fun ω => ∑ i ∈ Finset.range n, w i ω) 2 P ∧
    Integrable (fun ω => ∑ i ∈ Finset.range n, (w i ω)^2) P ∧
    (∫ ω, (∑ i ∈ Finset.range n, w i ω)^2 ∂P) =
      ∫ ω, ∑ i ∈ Finset.range n, (w i ω)^2 ∂P := by
  refine ⟨memLp_finsetSum _ (fun i _ => (hw i).lp),
    integrable_finsetSum _ (fun i _ =>
      (memLp_two_iff_integrable_sq (hw i).lp.aestronglyMeasurable).mp (hw i).lp),
    pythagoras (fun i _ => (hw i).lp) ?_⟩
  intro i _ j _ hij
  obtain ⟨K,hK⟩ := (hw i).bdd
  exact ((hw j).van ((hw i).meas.mono (F.mono (hp hij)) le_rfl) hK).2

#print axioms rows
end DotBias6.LogGrid
