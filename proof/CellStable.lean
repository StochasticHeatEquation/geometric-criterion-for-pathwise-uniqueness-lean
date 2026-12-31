import CellMecke

noncomputable section
open Set Filter MeasureTheory Topology Unified.Stable Unified.Shift
open scoped NNReal ENNReal
open Unified.Theory11 Unified.Local16 Unified.BridgeScale
namespace DotCM.Cells
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {α : Index}
    (N : MarkedPRM α P F) (k : ℝ≥0 → ℝ → ℝ)

def weight (T : ℝ≥0) (n : ℕ) : Point → ℝ :=
  {p : Point | p.1 ≤ T}.indicator
    (fun p => max (-(n:ℝ)) (min (n:ℝ) (k p.1 p.2.1 * max p.2.2 0)))

theorem weight_bounds (hp : ∀ t x, 0 ≤ k t x) (T : ℝ≥0) (n : ℕ) (p : Point) :
    0 ≤ weight k T n p ∧ ‖weight k T n p‖ ≤ (n:ℝ) ∧
    (weight k T n p ≠ 0 → k p.1 p.2.1 ≠ 0 ∧ 0 < p.2.2) := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  by_cases h : p.1 ≤ T
  · rw [weight,indicator_of_mem (show p ∈ {p : Point | p.1 ≤ T} from h)]
    have hy := mul_nonneg (hp p.1 p.2.1) (le_max_right p.2.2 (0:ℝ))
    have hh := le_min hn hy
    rw [max_eq_right ((neg_nonpos.mpr hn).trans hh),Real.norm_eq_abs,abs_of_nonneg hh]
    refine ⟨hh,min_le_left ..,fun he => ⟨?_,?_⟩⟩
    · intro e
      exact he (by rw [e,zero_mul,min_eq_right hn])
    · by_contra! e
      exact he (by rw [max_eq_right e,mul_zero,min_eq_right hn])
  · simp [weight,h]

theorem trunc_rep (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    N.value (trunc (exhaustion α) Nat.cast (driver (fun _ => k)) n) T ω =
      mass (exhaustion α n) (weight k T n) (N.N ω) -
      mass (exhaustion α n) (weight k T n) (intensity α) := by
  have h : MeasurableSet {p : Point | p.1 ≤ T} := measurableSet_le measurable_fst measurable_const
  unfold MarkedPRM.value raw trunc driver mass weight
  simp only [setIntegral_indicator (exhaustion α n).measurable,setIntegral_indicator h,inter_comm]

theorem pass_L1 {x : ℕ → Ω → ℝ} {y f : Ω → ℝ}
    (hx : ∀ n, Integrable (x n) P) (hy : Measurable y) (hf : Measurable f)
    {C : ℝ} (hb : ∀ ω, ‖f ω‖ ≤ C)
    (h : Tendsto (fun n => ∫⁻ ω, ‖x n ω - y ω‖ₑ ∂P) atTop (𝓝 0))
    (hle : ∀ n, (∫ ω, x n ω * f ω ∂P) ≤ 0) : (∫ ω, y ω * f ω ∂P) ≤ 0 := by
  suffices ht : Tendsto (fun n => ∫ ω, x n ω * f ω ∂P) atTop
      (𝓝 (∫ ω, y ω * f ω ∂P)) from le_of_tendsto ht (.of_forall hle)
  refine tendsto_integral_of_L1 _ (hy.mul hf).aestronglyMeasurable
    (.of_forall fun n => (hx n).mul_bdd hf.aestronglyMeasurable (ae_of_all _ hb)) ?_
  have ht := ENNReal.Tendsto.mul_const (b:=ENNReal.ofReal C) h (Or.inr ENNReal.ofReal_ne_top)
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) ?_
  intro n
  dsimp only [Pi.mul_apply]
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ω
  dsimp only
  rw [← sub_mul,eNorm_mul]
  exact mul_le_mul_right (by rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (by simpa using hb ω)) _

variable [F.IsComplete P] [F.IsRightContinuous]

/-- Canonical untruncated compensated score. For the cell increment k is
the indicator of the time-space rectangle. The condition concerns order
only on inserting one positive mark in the support of that indicator. -/
theorem stable_score (hk : Measurable (Function.uncurry k)) (hp : ∀ t x, 0 ≤ k t x)
    {I : ℝ≥0 → Ω → ℝ} (hi : Compensated N (driver (fun _ => k)) I) (T : ℝ≥0)
    (G : Measure Point → ℝ) (hg : Measurable G) {C : ℝ} (hb : ∀ ν, ‖G ν‖ ≤ C)
    (ho : ∀ᵐ p ∂intensity α, k p.1 p.2.1 ≠ 0 → 0 < p.2.2 → ∀ᵐ ω ∂P,
      G (N.N ω + Measure.dirac p) ≤ G (N.N ω)) :
    (∫ ω, I T ω * G (N.N ω) ∂P) ≤ 0 := by
  have hc : (∫⁻ ω, amplitudeClock α (fun _ => k) 0 T ω ^ (1/α.val) ∂P) < ∞ := by
    obtain ⟨w,hw⟩ := ((localCost_iff_amplitude (H:=fun _ : Ω => k) α
      (fun ω => hi.predictable.measurable.comp ((measurable_const (a:=ω)).prodMk measurable_id))).mp
        hi.localCost T).exists
    change (∫⁻ _ : Ω, amplitudeClock α (fun _ : Ω => k) 0 T w ^ (1/α.val) ∂P) < ∞
    rw [lintegral_const,measure_univ,mul_one]
    exact ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one (zero_le_one.trans α.property.1.le)) hw.ne
  let u := trunc (exhaustion α) Nat.cast (driver (Ω:=Ω) (fun _ => k))
  have hu : Approx α F (driver (fun _ => k)) u := canonical hi.predictable α
  have hx (n) : Integrable (N.value (u n) T) P := Laplace.value_int N (hu.finite n) T
  have hn : Measurable N.N := Measure.measurable_of_measurable_coe _ N.eval
  have hG : Measurable (fun ω => G (N.N ω)) := hg.comp hn
  refine pass_L1 hx ((driver_adapted hi T).mono (F.le T) le_rfl) hG
    (fun ω => hb (N.N ω)) (canonical_l1 hi T hc) ?_
  intro n
  have e : N.value (u n) T = fun ω =>
      mass (exhaustion α n) (weight k T n) (N.N ω) -
      mass (exhaustion α n) (weight k T n) (intensity α) := funext (trunc_rep N k T n)
  have i := hx n
  rw [e] at i ⊢
  have hm : Measurable (weight k T n) := by
    have mk : Measurable (fun p : Point => k p.1 p.2.1) :=
      hk.comp (measurable_fst.prodMk measurable_snd.fst)
    unfold weight
    exact (measurable_const.max (measurable_const.min
      (mk.mul (measurable_snd.snd.max measurable_const)))).indicator
        (measurableSet_le measurable_fst measurable_const)
  have h := weight_bounds k hp T n
  refine mecke_sign N _ _ hm (fun p => (h p).1) (fun p => (h p).2.1) i hg hb ?_
  filter_upwards [ho] with p h' he
  exact h' ((h p).2.2 he).1 ((h p).2.2 he).2

end DotCM.Cells
#check @DotCM.Cells.stable_score
#print axioms DotCM.Cells.trunc_rep
#print axioms DotCM.Cells.pass_L1
#print axioms DotCM.Cells.stable_score
