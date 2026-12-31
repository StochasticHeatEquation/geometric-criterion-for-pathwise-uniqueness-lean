import Unified.Theory05.WalshLimit

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}


variable [IsProbabilityMeasure P] {Z Y : ℝ≥0 → Ω → ℝ}


omit m in
theorem clip {x y z C ε : ℝ} (he : 0 < ε) (hc : 0 < C)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hb : x^2 ≤ C * y) :
    x ≤ min x (z+C/ε) + ε*y := by
  rcases le_total x (z+C/ε) with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (mul_nonneg he.le hy)
  rw [min_eq_right h]
  have h1 : C/ε ≤ x := by linarith
  have hx := (div_le_iff₀ he).mp h1
  have hx0 : 0 ≤ x := (div_nonneg hc.le he.le).trans h1
  have h2 : C*x ≤ C*(ε*y) := by
    nlinarith [mul_le_mul_of_nonneg_right hx hx0, mul_le_mul_of_nonneg_left hb he.le]
  exact (le_of_mul_le_mul_left h2 hc).trans (le_add_of_nonneg_left (by positivity))

omit [IsProbabilityMeasure P] in
theorem clip_le {f g h : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hh : Integrable h P) (hg0 : ∀ ω, 0 ≤ g ω) (hh0 : ∀ ω, 0 ≤ h ω)
    (hm : (∫ ω, g ω ∂P) = 1) {C ε : ℝ} (hc : 0 < C) (he : 0 < ε)
    (hb : ∀ ω, f ω ^ 2 ≤ C * g ω) (A : Set Ω) [IsFiniteMeasure P] :
    (∫ ω in A, f ω ∂P) ≤ (∫ ω in A, min (f ω) (h ω + C/ε) ∂P) + ε := by
  have hi : Integrable (fun ω => min (f ω) (h ω + C/ε)) P :=
    hf.inf (hh.add (integrable_const _))
  have hu := setIntegral_le_integral (s := A) hg (ae_of_all _ hg0)
  rw [hm] at hu
  refine (integral_mono hf.integrableOn (hi.add (hg.const_mul ε)).integrableOn
    (fun ω => clip he hc (hg0 ω) (hh0 ω) (hb ω))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi.integrableOn (hg.const_mul ε).integrableOn,integral_const_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right he.le hu)

omit [IsProbabilityMeasure P] in
theorem clip_limit {f : ℕ → Ω → ℝ} {h : Ω → ℝ}
    (hi : ∀ n, Integrable (f n) P) (h0 : ∀ n ω, 0 ≤ f n ω)
    (hh : Integrable h P) (hp : ∀ ω, 0 ≤ h ω)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (h ω)))
    {R : ℝ} (hr : 0 ≤ R) (A : Set Ω) [IsFiniteMeasure P] :
    Tendsto (fun n => ∫ ω in A, min (f n ω) (h ω + R) ∂P) atTop (𝓝 (∫ ω in A, h ω ∂P)) := by
  have hR : Integrable (fun ω => h ω + R) P := hh.add (integrable_const _)
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    ((hi n).inf hR).aestronglyMeasurable.restrict) hR.integrableOn ?_ ?_
  · intro n
    apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (h0 n ω) (add_nonneg (hp ω) hr))]
    exact min_le_right ..
  · apply ae_restrict_of_ae
    filter_upwards [hl] with ω hω
    simpa only [min_eq_left (le_add_of_nonneg_right hr : h ω ≤ h ω + R)] using
      hω.min (tendsto_const_nhds (x := h ω + R))

end Theory05.Walsh
