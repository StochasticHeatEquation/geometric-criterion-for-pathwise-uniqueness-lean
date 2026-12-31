import Unified.Theory06.VagueTests

noncomputable section
open MeasureTheory Set Filter SheTheorem
open scoped Topology CompactlySupported ENNReal
namespace Unified.Theory06.Vague

def valueY (μ : Measure ℝ) := ∫ x, heatKernel 128 x ∂μ

def withinY (μ : Measure ℝ) (L : ℝ) :=
  Integrable (heatKernel 128) μ ∧ valueY μ ≤ L

theorem heat_tests :
    ∃ g : ℕ → Test, (∀ k x, 0 ≤ g k x ∧ g k x ≤ heatKernel 128 x) ∧
      ∀ x, ∀ᶠ k in atTop, g k x = heatKernel 128 x := by
  choose f a _ b c using fun k : ℕ => exists_continuous_one_zero_of_isCompact
    (isCompact_Icc (a := -(k:ℝ)) (b := k)) isClosed_empty (disjoint_empty _)
  let g : ℕ → Test := fun k => ⟨⟨fun x => f k x * heatKernel 128 x,
    (f k).continuous.mul (continuous_heatKernel (by norm_num))⟩,
      (b k).mul_right (f' := heatKernel 128)⟩
  refine ⟨g,fun k x => ⟨mul_nonneg (c k x).1 (heatKernel_nonneg _ _),
    mul_le_of_le_one_left (heatKernel_nonneg _ _) (c k x).2⟩,fun x => ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with k hk
  have q : f k x = 1 := a k (abs_le.mp hk)
  change f k x * heatKernel 128 x = _
  rw [q,one_mul]

/-- No integrability assumption on the limit. Fatou applied to compact
lower tests gives both integrability and the lower semicontinuity bound. -/
theorem lower_closed {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {L : ℝ}
    (p : 0 ≤ L)
    (h : ∀ g : Test, (∀ x, 0 ≤ g x ∧ g x ≤ heatKernel 128 x) →
      (∫ x, g x ∂μ) ≤ L) : withinY μ L := by
  obtain ⟨g,r,t⟩ := heat_tests
  let f (k : ℕ) (x : ℝ) := ENNReal.ofReal (g k x)
  have m (k : ℕ) : Measurable (f k) := (g k).continuous.measurable.ennreal_ofReal
  have e (x : ℝ) : ENNReal.ofReal (heatKernel 128 x) = liminf (fun k => f k x) atTop := by
    symm
    apply Tendsto.liminf_eq
    exact tendsto_const_nhds.congr' ((t x).mono fun k hk =>
      congrArg ENNReal.ofReal hk.symm)
  have w : (∫⁻ x, ENNReal.ofReal (heatKernel 128 x) ∂μ) ≤ ENNReal.ofReal L := by
    simp_rw [e]
    refine (lintegral_liminf_le m).trans (liminf_le_of_frequently_le
      (Eventually.of_forall fun k => ?_).frequently)
    unfold f
    rw [← ofReal_integral_eq_lintegral_ofReal (g k).integrable
      (Eventually.of_forall fun x => (r k x).1)]
    exact ENNReal.ofReal_le_ofReal (h (g k) (r k))
  have nn : 0 ≤ᵐ[μ] heatKernel 128 := Eventually.of_forall fun _ => heatKernel_nonneg _ _
  have i : Integrable (heatKernel 128) μ :=
    ⟨(continuous_heatKernel (by norm_num)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal nn).mpr (w.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i nn] at w
  have b := ENNReal.toReal_mono ENNReal.ofReal_ne_top w
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae nn),ENNReal.toReal_ofReal p] at b
  exact ⟨i,b⟩

theorem vague_Y {seq : ℕ → Measure ℝ} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (fin : ∀ n, IsLocallyFiniteMeasure (seq n)) (v : realVague seq μ)
    (i : ∀ n, Integrable (heatKernel 128) (seq n)) {y : ℕ → ℝ} {L : ℝ}
    (b : ∀ n, valueY (seq n) ≤ y n) (t : Tendsto y atTop (𝓝 L)) : withinY μ L := by
  refine lower_closed (ge_of_tendsto t (Eventually.of_forall fun n =>
    le_trans (integral_nonneg fun _ => heatKernel_nonneg _ _) (b n))) fun g r => ?_
  exact le_of_tendsto_of_tendsto (v g) t (Eventually.of_forall fun n =>
    le_trans (integral_mono g.integrable (i n) (fun x => (r x).2)) (b n))

theorem state_represents (L : ℝ) (x : Chart L) :
    ∃ μ : Measure ℝ, IsLocallyFiniteMeasure μ ∧ withinY μ L ∧ code μ = x.val := by
  obtain ⟨μ,m,e,s,t⟩ := code_represents L x
  exact ⟨μ,m,vague_Y (fun _ => inferInstance) t
    (fun n => moment_int (s n).val (by norm_num)) (fun n => (s n).property)
    (tendsto_const_nhds (x := L)),e⟩

theorem truncation {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {L : ℝ}
    (h : withinY μ L) : code μ ∈ hull L := by
  let s (n : ℕ) := Icc (-(n:ℝ)) (n:ℝ)
  let ν (n : ℕ) : State := ⟨μ.restrict (s n),⟨by
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩⟩
  have b (n : ℕ) : Y (ν n) ≤ L :=
    le_trans (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ => heatKernel_nonneg _ _) h.1) h.2
  refine mem_closure_of_tendsto (b := atTop) (f := fun n : ℕ => vector L ⟨ν n,b n⟩)
    (tendsto_pi_nhds.mpr fun g => ?_) (Eventually.of_forall fun _ => mem_range_self _)
  obtain ⟨k,hk⟩ := compactBox g.val
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  change (∫ x, g.val x ∂μ) = ∫ x in s n, g.val x ∂μ
  have u : (k:ℝ) ≤ n := by exact_mod_cast hn
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  exact fun x hx => hk x fun y => hx ⟨(neg_le_neg u).trans y.1,y.2.trans u⟩

theorem mem_hull {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {L : ℝ} :
    code μ ∈ hull L ↔ withinY μ L := by
  refine ⟨fun h => ?_,truncation⟩
  obtain ⟨ν,m,b,e⟩ := state_represents L ⟨code μ,h⟩
  exact code_inj (μ := ν) (ν := μ) e ▸ b

end Unified.Theory06.Vague
