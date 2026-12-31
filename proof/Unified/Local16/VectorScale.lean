import Unified.Local16.VectorLocal

/-! Scale-free capped-risk estimate under the actual tilted law. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P]
  (c : Control a) {l : ℝ} {u : Paths.Field Ω} (D : MarkedPRM a P F)
  (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
  (hb : ∀ z, |c.field l u z| ≤ 1 / 2)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {H : Ω × Point → E}

private theorem unit_bound (x : ℝ≥0∞) :
    x + (2*x / ENNReal.ofReal (1/2)^2 + 3*x / ENNReal.ofReal (1/2)) = 15*x := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  simp only [ENNReal.ofReal_one,ENNReal.ofReal_ofNat,div_eq_mul_inv,one_mul,ENNReal.inv_pow,
    inv_inv]
  ring

theorem vector_scale (h : Vector.Pred F H) (T : ℝ≥0) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    let Q := c.law D hl hu hb T
    let J := Vector.compensated a D.N (fun z => 1+c.field l u z) (Vector.thin a H n)
    Q {ω | ∃ t ≤ T, r < ‖J t ω‖} ≤ 15 * risk a Q (fun z => ‖H z‖ / r) T := by
  intro Q J
  let K := Vector.thin a H n
  let V := fun z => r⁻¹ • K z
  let g := fun z => ‖K z‖ / r
  have hw := Vector.thin_approx a h
  have hv : Vector.Pred F V := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact Measurable.smul measurable_const (Vector.thin_pred a h n)
  have hg : SimpleWindow a F g := by
    obtain ⟨A,hA⟩ := (hw.finite n).support
    obtain ⟨B,hB⟩ := (hw.finite n).bounded
    refine ⟨Measurable.div (hw.finite n).pred measurable_const,
      ⟨B/r,fun z => ?_⟩,A,fun z hz => by simp [g,K,hA z hz]⟩
    unfold g
    rw [norm_div,Real.norm_of_nonneg hr.le]
    exact div_le_div_of_nonneg_right (hB z) hr.le
  have hd (z) : ‖V z‖ ≤ |g z| := by
    unfold V g
    rw [norm_smul,norm_inv,Real.norm_of_nonneg hr.le,inv_mul_eq_div]
    exact le_abs_self _
  have hgate := c.vector_gate D hl hu hb hv hg hd T zero_lt_one
  simp only [unit_bound] at hgate
  refine le_trans (measure_mono ?_) (hgate.trans (mul_le_mul_right ?_ _))
  · rintro ω ⟨t,ht,he⟩
    refine ⟨t,ht,?_⟩
    have hx : Vector.compensated a D.N (fun z => 1+c.field l u z) V t ω = r⁻¹ • J t ω := by
      unfold J V K Vector.compensated
      simp_rw [smul_comm (1+c.field l u _) r⁻¹]
      rw [integral_smul,integral_smul,smul_sub]
    rw [hx,norm_smul,norm_inv,Real.norm_of_nonneg hr.le,inv_mul_eq_div,lt_div_iff₀ hr,one_mul]
    exact he
  · refine lintegral_mono fun ω => min_le_min le_rfl (lintegral_mono fun p => ?_)
    have he : ‖g (ω,p)‖ₑ ≤ ‖‖H (ω,p)‖ / r‖ₑ := by
      simp only [g,Real.eNorm_eq_ofReal_abs,abs_div]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hw.dom n _) (abs_nonneg _))
    exact min_le_min (pow_le_pow_left₀ zero_le he 2) he

end Unified.Local16.Control
