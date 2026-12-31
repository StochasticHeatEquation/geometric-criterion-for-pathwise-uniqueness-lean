import L13PulseRead

/- Actual full-line and Dirichlet impulses, with arbitrary finite
   starting measures. Singular atoms require formulas at every start. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace OrderChain.Stability Unified.Conv
namespace OrderChain.Spread
open Unified Unified.Conv Unified.Theory10 Unified.LinearInputs16 Unified.Physical27 SHEUnified.R2
open OrderChain.Rank (H)
open OrderChain.Analytic (nonneg monotone row_comp)
set_option maxHeartbeats 750000

variable {D E : Domain} {a b : ℝ} {μ ν : FiniteMeasure ℝ} {f : ℝ → ℝ}


open OrderChain.Impulse (width frac rate Time)
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} {T : ℝ≥0} {n l : ℕ} {I : Inserts F n} {J : Inserts F l}

open OrderChain.Impulse (weighted weighted_order lag_pos width_pos frac_one frac_range rate_pos)
variable (hD : ValidDomain D)

def early (hD : ValidDomain D) (p : ℝ × ℝ) (r : Time) : FiniteMeasure ℝ →+ ℝ where
  toFun μ := if r < (p.1.toNNReal : Time) then run D μ (p.1-r.untopA) p.2 else 0
  map_zero' := by split <;> simp [run]
  map_add' μ ν := by
    by_cases hr : r < (p.1.toNNReal : Time)
    · have ha := sub_pos.mpr (lag_pos hr)
      simp only [ite_eq_left hr,run,FiniteMeasure.toMeasure_add,
        integral_add_measure (ker_int hD ha μ p.2) (ker_int hD ha ν p.2)]
    simp only [ite_eq_right hr,add_zero]

lemma early_eval (p : ℝ × ℝ) (r : Time) (μ : FiniteMeasure ℝ) :
    early hD p r μ = if r < (p.1.toNNReal : Time) then run D μ (p.1-r.untopA) p.2 else 0 := rfl

lemma early_nonneg (p : ℝ × ℝ) (r : Time) (μ : FiniteMeasure ℝ) :
    0 ≤ early hD p r μ := by
  rw [early_eval]
  split
  next hr => exact run_pos hD (sub_pos.mpr (lag_pos hr)) μ _
  exact le_rfl

lemma early_mono (hE : ValidDomain E) (h : spatialDomain D ⊆ spatialDomain E)
    (p : ℝ × ℝ) (r : Time) (μ ν : FiniteMeasure ℝ)
    (hm : μ.toMeasure ≤ ν.toMeasure) : early hD p r μ ≤ early hE p r ν := by
  rw [early_eval,early_eval]
  split
  next hr => exact run_order hD hE h (sub_pos.mpr (lag_pos hr)) hm _
  exact le_rfl

def pulse (hD : ValidDomain D) (k : ℕ) (I : Inserts F n) (ω : Ω) (p : ℝ × ℝ) : ℝ :=
  weighted I ω (fun r => rate k p.1 r.untopA) (early hD p)
def spread (hD : ValidDomain D) (k : ℕ) (I : Inserts F n) (ω : Ω) (p : ℝ × ℝ) : ℝ :=
  weighted I ω (fun r => frac k p.1 r.untopA) (early hD p)
def raw (hD : ValidDomain D) (I : Inserts F n) (ω : Ω) (p : ℝ × ℝ) : ℝ :=
  ∑ i, early hD p (I.time i ω) (I.mass i ω)

theorem pulse_order (hE : ValidDomain E) (h : spatialDomain D ⊆ spatialDomain E)
    (ho : OrderedImpulses P T I J) :
    ∀ᵐ ω ∂P, ∀ (k : ℕ) (p : ℝ × ℝ), p.1.toNNReal ≤ T →
      (0 ≤ pulse hD k I ω p ∧ pulse hD k I ω p ≤ pulse hE k J ω p) ∧
      spread hD k I ω p ≤ spread hE k J ω p := by
  filter_upwards [weighted_order ho] with ω hw k p hp
  have hz : ∀ r, (T : Time) < r → ∀ μ, early hD p r μ = 0 ∧ early hE p r μ = 0 := by
    intro r hr μ
    have hl : ¬ r < (p.1.toNNReal : Time) := (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hp) hr).not_gt
    exact ⟨(early_eval _ _ _ _).trans (ite_eq_right hl),(early_eval _ _ _ _).trans (ite_eq_right hl)⟩
  refine ⟨⟨?_,hw _ _ _ (fun _ => rate_pos _ _ _) hz (fun r _ => early_mono hD hE h p r)⟩,
    hw _ _ _ (fun _ => (frac_range _ _ _).1) hz (fun r _ => early_mono hD hE h p r)⟩
  unfold pulse Impulse.weighted
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (rate_pos _ _ _) (early_nonneg _ _ _ _)

lemma early_meas (r : Time) (μ : FiniteMeasure ℝ) :
    Measurable (fun p : (ℝ × ℝ) => early hD p r μ) := by
  by_cases hr : r = ⊤
  · simp only [hr,early_eval,not_top_lt,ite_false]
    exact measurable_const
  have hc : (r.untopA : Time) = r := by
    rw [WithTop.untopA_eq_untop hr,WithTop.coe_untop]
  have ht : MeasurableSet {p : (ℝ × ℝ) | r < (p.1.toNNReal : Time)} := by
    have e : {p : (ℝ × ℝ) | r < (p.1.toNNReal : Time)} =
        {p : (ℝ × ℝ) | r.untopA < p.1.toNNReal} := by
      ext p
      change r < (p.1.toNNReal : Time) ↔ r.untopA < p.1.toNNReal
      exact (show r < (p.1.toNNReal : Time) ↔ (r.untopA : Time) < (p.1.toNNReal : Time)
        by rw [hc]).trans WithTop.coe_lt_coe
    rw [e]
    exact measurableSet_lt measurable_const measurable_fst.real_toNNReal
  simp only [early_eval]
  refine Measurable.ite ht ?_ measurable_const
  exact (run_meas D μ).comp ((measurable_fst.sub measurable_const).prodMk measurable_snd)

lemma spread_meas (k : ℕ) (I : Inserts F n) (ω : Ω) : Measurable (spread hD k I ω) := by
  unfold spread Impulse.weighted
  apply Finset.measurable_fun_sum
  intro i _
  refine Measurable.mul ?_ (early_meas hD _ _)
  change Measurable (fun p : (ℝ × ℝ) => frac k p.1 (I.time i ω).untopA)
  unfold frac
  fun_prop

lemma raw_meas (I : Inserts F n) (ω : Ω) : Measurable (raw hD I ω) := by
  unfold raw
  apply Finset.measurable_fun_sum
  exact fun i _ => early_meas hD _ _

lemma raw_mem (T : ℝ≥0) (I : Inserts F n) (ω : Ω) :
    MemLp (raw hD I ω) 2 (Clock.spaceTime T) := by
  refine (Impulse.raw_mem T I ω).mono (raw_meas hD I ω).aestronglyMeasurable ?_
  filter_upwards with p
  have hn : 0 ≤ raw hD I ω p := Finset.sum_nonneg fun _ _ => early_nonneg _ _ _ _
  rw [Real.norm_of_nonneg hn,Impulse.raw_eq]
  refine le_trans ?_ (le_abs_self _)
  apply Finset.sum_le_sum
  intro i _
  rw [early_eval,Impulse.earlier_eval]
  split
  next hr => exact free_bound hD (sub_pos.mpr (lag_pos hr)) _ _
  exact le_rfl

lemma spread_bound (k : ℕ) (I : Inserts F n) (ω : Ω) (p : (ℝ × ℝ)) :
    spread hD k I ω p ∈ Icc 0 (raw hD I ω p) := by
  unfold raw
  unfold spread Impulse.weighted
  exact ⟨Finset.sum_nonneg fun _ _ =>
    mul_nonneg (frac_range _ _ _).1 (early_nonneg _ _ _ _),
    Finset.sum_le_sum fun _ _ =>
      mul_le_of_le_one_left (early_nonneg _ _ _ _) (frac_range _ _ _).2⟩

lemma spread_exact (I : Inserts F n) (ω : Ω) (p : (ℝ × ℝ)) :
    ∀ᶠ k in atTop, spread hD k I ω p = raw hD I ω p := by
  have hi : ∀ᶠ k in atTop, ∀ i,
      frac k p.1 (I.time i ω).untopA * early hD p (I.time i ω) (I.mass i ω) =
        early hD p (I.time i ω) (I.mass i ω) := by
    apply eventually_all.mpr
    intro i
    by_cases h : I.time i ω < (p.1.toNNReal : Time)
    · filter_upwards [frac_one (lag_pos h)] with k hk
      rw [hk,one_mul]
    exact Eventually.of_forall fun _ => by rw [early_eval,ite_eq_right h,mul_zero]
  filter_upwards [hi] with k hk
  unfold raw
  unfold spread Impulse.weighted
  exact Finset.sum_congr rfl fun i _ => hk i

theorem pulse_square (T : ℝ≥0) (k : ℕ) (I : Inserts F n) (ω : Ω) :
    MemLp (pulse hD k I ω) 2 (Clock.spaceTime T) := by
  have hm : Measurable (pulse hD k I ω) := by
    unfold pulse Impulse.weighted
    apply Finset.measurable_fun_sum
    intro i _
    refine Measurable.mul ?_ (early_meas hD _ _)
    exact Measurable.ite (measurable_fst measurableSet_Ioc) measurable_const measurable_const
  refine (raw_mem hD T I ω).of_le_mul (c := 1 / width k) hm.aestronglyMeasurable ?_
  filter_upwards with p
  have hp : 0 ≤ pulse hD k I ω p := by
    unfold pulse Impulse.weighted
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (rate_pos _ _ _) (early_nonneg _ _ _ _)
  have hn : 0 ≤ raw hD I ω p := by
    unfold raw
    exact Finset.sum_nonneg fun _ _ => early_nonneg _ _ _ _
  rw [Real.norm_of_nonneg hp,Real.norm_of_nonneg hn,raw,Finset.mul_sum]
  unfold pulse Impulse.weighted
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (early_nonneg _ _ _ _)
  change rate k p.1 (I.time i ω).untopA ≤ _
  unfold rate
  split
  · exact le_rfl
  exact one_div_nonneg.mpr (width_pos k).le

/-- Pathwise L² convergence. No expectation of the start or the list is taken. -/
theorem square_limit (T : ℝ≥0) (I : Inserts F n) (ω : Ω) :
    Tendsto (fun k => ∫ p, (spread hD k I ω p - raw hD I ω p)^2
      ∂Clock.spaceTime T) atTop (𝓝 0) := by
  let f := raw hD I ω
  have hm := raw_mem hD T I ω
  have h := tendsto_integral_of_dominated_convergence (μ := Clock.spaceTime T)
      (F := fun k p => (spread hD k I ω p - f p)^2) (f := fun _ => (0:ℝ))
      (fun p => f p ^ 2)
      (fun k => (((spread_meas hD k I ω).aestronglyMeasurable.sub
        hm.aestronglyMeasurable).pow 2)) hm.integrable_sq
  have hb : ∀ k, ∀ᵐ p ∂Clock.spaceTime T, ‖(spread hD k I ω p - f p)^2‖ ≤ f p ^ 2 := by
    intro k
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hx : spread hD k I ω p ∈ Icc 0 (f p) := spread_bound hD k I ω p
    nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2),sq_nonneg (spread hD k I ω p)]
  specialize h hb (ae_of_all _ fun p => by
    apply tendsto_const_nhds.congr'
    filter_upwards [spread_exact hD I ω p] with k hk
    simp [f,hk])
  simpa only [integral_zero,f] using h


end OrderChain.Spread
#check OrderChain.Spread.pulse_order
#check OrderChain.Spread.square_limit
#print axioms OrderChain.Spread.pulse_order
#print axioms OrderChain.Spread.pulse_square
#print axioms OrderChain.Spread.square_limit
