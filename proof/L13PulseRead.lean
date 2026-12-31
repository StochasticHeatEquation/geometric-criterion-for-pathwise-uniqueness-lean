import L13Spread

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

def obs (D : Domain) (f : ℝ → ℝ) (b x : ℝ) :=
  ∫ y, analyticKernel D b x y * f y

lemma obs_mem (hD : ValidDomain D) (hb : 0 < b) (hf : MemLp f 2 volume) :
    MemLp (obs D f b) 2 volume := by
  have h := Analytic.formula hD (Real.toNNReal_pos.mpr hb) (hf.toLp _)
  refine (Lp.memLp (Analytic.op hD 0 b.toNNReal (hf.toLp _))).ae_eq ?_
  filter_upwards [h] with y hy
  rw [hy,NNReal.coe_zero,sub_zero,Real.coe_toNNReal _ hb.le,obs]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

theorem after (hD : ValidDomain D) (ha : 0 < a) (hb : 0 < b)
    (μ : FiniteMeasure ℝ) (hf : MemLp f 2 volume) :
    (∫ y, run D μ a y * obs D f b y) = ∫ x, obs D f (a+b) x ∂μ.toMeasure := by
  rw [exchange hD ha μ (obs_mem hD hb hf)]
  exact integral_congr_ae (ae_of_all _ fun x => (row_comp hD ha hb x hf).symm)

def trial (D : Domain) (μ : FiniteMeasure ℝ) (k : ℕ) (r t : ℝ) (f : ℝ → ℝ) :=
  ∫ s in Ioc r (min t (r+width k)), (1 / width k) *
    (∫ y, run D μ (s-r) y * obs D f (t-s) y)

theorem trial_eq (hD : ValidDomain D) (μ : FiniteMeasure ℝ) (k : ℕ) (r t : ℝ)
    (hf : MemLp f 2 volume) :
    trial D μ k r t f = frac k t r * ∫ x, obs D f (t-r) x ∂μ.toMeasure := by
  apply Impulse.pulse_formula
  intro s hr ht
  rw [after hD (sub_pos.mpr hr) (sub_pos.mpr ht) μ hf,show s-r+(t-s)=t-r by ring]

theorem trial_limit (hD : ValidDomain D) (μ : FiniteMeasure ℝ) {r t : ℝ}
    (hr : r < t) (hf : MemLp f 2 volume) :
    ∀ᶠ k in atTop, trial D μ k r t f = ∫ x, obs D f (t-r) x ∂μ.toMeasure := by
  filter_upwards [Impulse.frac_one hr] with k hk
  rw [trial_eq hD μ k r t hf,hk,one_mul]

def read (D : Domain) (I : Inserts F n) (ω : Ω) (k : ℕ) (t : ℝ≥0) (f : ℝ → ℝ) :=
  ∑ i, if I.time i ω < (t : Time) then
    trial D (I.mass i ω) k (I.time i ω).untopA t f
    else if I.time i ω = (t : Time) then ∫ y, f y ∂(I.mass i ω).toMeasure else 0

theorem end_read (hD : ValidDomain D) (I : Inserts F n) (ω : Ω) (t : ℝ≥0)
    (hf : MemLp f 2 volume)
    (hsupp : ∀ i, I.time i ω = (t:Time) →
      ∀ᵐ y ∂(I.mass i ω).toMeasure, y ∈ spatialDomain D) :
    ∀ᶠ k in atTop, read D I ω k t f =
      ∑ i, if I.time i ω ≤ (t:Time) then
        ∫ y, stableTest D t f ((I.time i ω).untopA,y) ∂(I.mass i ω).toMeasure else 0 := by
  have ht (i) (h : I.time i ω < (t:Time)) :
      (I.time i ω).untopA < t := by
    have he : ((I.time i ω).untopA : Time) = I.time i ω := by
      rw [WithTop.untopA_eq_untop (ne_top_of_lt h),WithTop.coe_untop]
    exact WithTop.coe_lt_coe.mp (he.trans_lt h)
  have hh : ∀ᶠ k in atTop, ∀ i, I.time i ω < (t:Time) →
      trial D (I.mass i ω) k (I.time i ω).untopA t f =
      ∫ y, stableTest D t f ((I.time i ω).untopA,y) ∂(I.mass i ω).toMeasure := by
    apply eventually_all.mpr
    intro i
    by_cases h : I.time i ω < (t:Time)
    · filter_upwards [trial_limit hD (I.mass i ω) (NNReal.coe_lt_coe.mpr (ht i h)) hf]
        with k hk _
      rw [hk]
      exact integral_congr_ae (ae_of_all _ fun y => (canonical_test_analytic D hD (ht i h) f y).symm)
    exact Eventually.of_forall fun _ a => (h a).elim
  filter_upwards [hh] with k hk
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy (I.time i ω) (t:Time) with h|h|h
  · rw [ite_eq_left h,ite_eq_left h.le,hk i h]
  · rw [ite_eq_right h.not_lt,ite_eq_left h,ite_eq_left h.le,h,
      show (t:Time).untopA = t from by rw [WithTop.untopA_eq_untop (WithTop.coe_lt_top t).ne] <;> rfl]
    apply integral_congr_ae
    filter_upwards [hsupp i h] with y hy
    rw [canonical_test_zero,indicator_of_mem hy]
  rw [ite_eq_right h.not_gt,ite_eq_right h.ne',ite_eq_right h.not_ge]

end OrderChain.Spread
#check OrderChain.Spread.trial_eq
#check OrderChain.Spread.end_read
#print axioms OrderChain.Spread.trial_eq
#print axioms OrderChain.Spread.end_read
