import Unified.Hit27.HitLaplace27
import Mathlib.Probability.Martingale.OptionalSampling

noncomputable section
open MeasureTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace Unified.Hit27
open Laplace30

variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}
    {u R x b M k a C C₁ : ℝ}

def gap : ℝ := 1-exp (-1)
theorem gap_pos : 0 < gap := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))

def event (X : Ω → State) (x R u b : ℝ) : Set Ω :=
  {w | (u^b)^2 < (X w).toMeasure.real (Metric.ball x (3/4*R*√u))}

def flag (X : Ω → State) (x R u b : ℝ) : Ω → ℝ :=
  (event X x R u b).indicator (fun _ => (1:ℝ))

omit [IsProbabilityMeasure P] in
theorem event_iff (hu : 0 < u) (X : Ω → State) (x R b : ℝ) (w : Ω) :
    w ∈ event X x R u b ↔ 1 < obs (test x R u b) (X w) := by
  rw [test_value,lt_div_iff₀ (by positivity),one_mul]
  rfl

theorem conditional_test {X : Ω → State} (hX : Measurable[m] X)
    (hu : 0 < u) (hle : G ≤ m) (x R b : ℝ) :
    ∀ᵐ w ∂P, gap * P[flag X x R u b | G] w ≤
      1 - P[(fun z => payoff (test x R u b) (X z)) | G] w := by
  let f := test x R u b
  let H := flag X x R u b
  let g := fun w => payoff f (X w)
  have hf := test_ok hu x R b
  have hA : MeasurableSet[m] (event X x R u b) := by
    rw [show event X x R u b = {w | 1 < obs f (X w)} from Set.ext (event_iff hu X x R b)]
    exact measurableSet_lt measurable_const (hf.obs_meas.comp hX)
  have hi : Integrable H P := (integrable_const (1:ℝ)).indicator hA
  have hg : Integrable g P :=
    .of_bound ((hf.obs_meas.comp hX).neg.exp).aestronglyMeasurable 1 <|
      ae_of_all _ fun w => by
        change ‖payoff f (X w)‖ ≤ 1
        rw [payoff,Real.norm_of_nonneg (exp_pos _).le]
        exact hf.payoff_le _
  have hm : gap • H ≤ᵐ[P] ((fun _ => (1:ℝ)) - g) := by
    filter_upwards with w
    change gap * (event X x R u b).indicator (fun _ => (1:ℝ)) w ≤ 1-payoff f (X w)
    by_cases hw : w ∈ event X x R u b
    · rw [indicator_of_mem hw,mul_one]
      exact sub_le_sub_left (exp_le_exp.mpr
        (neg_le_neg ((event_iff hu X x R b w).mp hw).le)) _
    rw [indicator_of_notMem hw,mul_zero]
    exact sub_nonneg.mpr (hf.payoff_le _)
  have hb := condExp_mono (m:=G) (hi.smul gap) ((integrable_const _).sub hg) hm
  filter_upwards [hb,condExp_smul (μ:=P) gap H G,condExp_sub (integrable_const (1:ℝ)) hg G]
    with w hw he hs
  rw [he,hs,condExp_const hle] at hw
  exact hw

def leading (C C₁ : ℝ) := C*(C₁+1)/gap
def remainder (b M C₁ : ℝ) := outsideRate b M C₁/gap

theorem transfer {p q ε : ℝ}
    (hp : gap*p ≤ 1-q)
    (hq : 1-q ≤ (C*(C₁+1))*u^b*(lag u)^(-a) + outsideRate b M C₁*u^M + ε) :
    p ≤ leading C C₁*u^b*(lag u)^(-a) + remainder b M C₁*u^M + ε/gap := by
  refine ((le_div_iff₀ gap_pos).mpr (by rw [mul_comm]; exact hp.trans hq) :
    p ≤ ((C*(C₁+1))*u^b*(lag u)^(-a) + outsideRate b M C₁*u^M + ε) / gap).trans_eq ?_
  unfold leading remainder
  ring

theorem stopped_slice {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime F σ)
    (r : ℝ≥0) (U : Ω → ℝ) :
    P[U | hσ.measurableSpace] =ᵐ[P.restrict {w | σ w = r}] P[U | F r] := by
  refine condExp_ae_eq_restrict_of_measurableSpace_eq_on hσ.measurableSpace_le
    (F.le r) (hσ.measurableSet_eq' r) fun A => ?_
  rw [Set.inter_comm _ A,IsStoppingTime.measurableSet_inter_eq_iff]

/-- On the event at the selected index. Any additional event E may be
    intersected with it. On a miss there is no required estimate. -/
theorem hit_exceedance_conditional {J : ℕ}
    (r : Fin J → ℝ≥0) (vStar : ℝ≥0) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime F σ)
    (X : Ω → State) (Y Z : Fin J → Ω → State) (hX : Measurable[m] X)
    (Q : Fin J → Terminal) (ε : ℝ)
    (hu : 0 < u) (hu1 : u ≤ 1) (hl : 7 ≤ |log u|) (hk : 0 ≤ k)
    (ha : 0 ≤ a) (hR : 8 ≤ R) (hc : 0 ≤ C₁) (hC : 0 ≤ C) (he : 0 ≤ ε)
    (hgrid : ∀ i, lag u ≤ (vStar:ℝ)-r i ∧ (vStar:ℝ)-r i ≤ 2*lag u)
    (hp : ∀ i μ, IsProbabilityMeasure (Q i μ))
    (hm : ∀ i, OrdinaryMean (Q i) ((vStar:ℝ)-r i))
    (hs : ∀ i, ShortError (Q i) (test x R u b) ((vStar:ℝ)-r i) a C ε)
    (restart : ∀ i, P[(fun w => payoff (test x R u b) (X w)) | F (r i)] =ᵐ[P]
      fun w => value (Q i) (test x R u b) (Y i w + Z i w))
    (M : ℝ) :
    ∀ᵐ w ∂P, ∀ i, σ w = r i →
      (Y i w).toMeasure.real (Metric.ball x (R*√u)) ≤ C₁*u^b →
      HeatStart.evolve (Y i w) (2*u) x ≤ C₁*u^k →
      mass (Z i w) ≤ u^b →
      P[flag X x R u b | hσ.measurableSpace] w ≤
        leading C C₁*u^b*(lag u)^(-a) + remainder b M C₁*u^M + ε/gap := by
  apply ae_all_iff.mpr
  intro i
  have hA : MeasurableSet[m] {w | σ w = r i} :=
    hσ.measurableSpace_le _ (hσ.measurableSet_eq' _)
  have slice := (ae_restrict_iff' hA).mp
    (stopped_slice (P:=P) hσ (r i) (flag X x R u b))
  filter_upwards [slice,conditional_test (P:=P) hX hu (F.le (r i)) x R b,restart i]
    with w hw hb hr heq hi hy hz
  rw [hw heq]
  rw [hr] at hb
  exact transfer hb (deterministic_loss (hp i) (hm i) hu hu1 hl hk ha
    (hgrid i).1 (hgrid i).2 hR hc hC he (hs i) (Y i w) (Z i w) hy hi hz M)

theorem fixed_grid_error {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => e n / gap) atTop (𝓝 0) := by
  simpa using he.div_const gap

end Unified.Hit27
