import Unified.Theory10.CoreLaw

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)
open SheTheorem Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv
variable {u v c : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}
variable {L : ℝ} (A : Heat) (hc : Multiplier F U c L) [F.IsComplete P] [F.IsRightContinuous]
    {G : Ω → ℝ × ℝ → ℝ}
variable {φ : ℝ → ℝ} {B : ℝ} {f : ℝ≥0 × ℝ → ℝ}
open Unified.Gaussian
open scoped BoundedContinuousFunction
variable {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {X : ℕ → Ω → FiniteMeasure ℝ} {Y : Ω → FiniteMeasure ℝ}
    {K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ} {Z : (ℝ → ℝ) → Ω → ℝ}
variable {ξ ν : Ω → FiniteMeasure ℝ} {n : ℕ} {I : Inserts F n} {q : Ω × ℝ≥0 × ℝ → ℝ}
variable {ε : ℕ → ℝ} {J : ℕ → ℝ≥0 → Ω → ℝ} {J₀ : ℝ≥0 → Ω → ℝ}
    {r : ℕ → Ω → ℝ} {r₀ z : Ω → ℝ}

/-- The terminal row is evaluation, including at S=0. No upper bound
on the heat density uniform in the lag is needed. -/
theorem regular_heat (S : ℝ≥0) : RegularKernel (heatTest S) := by
  refine ⟨?_,fun hf => heatTest_meas S hf,?_⟩
  · intro p
    rcases lt_trichotomy p.1 S with h|h|h
    · simp only [heatTest,ite_eq_right h.ne,backwardTest]
      have hk : RegularKernel (fun φ : ℝ → ℝ => φ) :=
        ⟨eval_regular,fun h => h,fun h => h⟩
      exact hk.integral (integrable_heatKernel_sub
        (sub_pos.mpr (NNReal.coe_lt_coe.mpr h)) p.2)
    · simp only [heatTest,h,ite_true]
      exact eval_regular _
    simp only [heatTest,ite_eq_right h.ne',backwardTest_zero h.le]
    exact zero_regular
  intro φ B hb p
  have hb0 := (norm_nonneg _).trans (hb 0)
  rcases lt_trichotomy p.1 S with h|h|h
  · have hp := sub_pos.mpr (NNReal.coe_lt_coe.mpr h)
    simp only [heatTest,ite_eq_right h.ne,backwardTest]
    by_cases hi : Integrable (fun y => heatKernel ((S:ℝ) - p.1) (p.2-y) * φ y)
    · refine (norm_integral_le_integral_norm _).trans
        ((integral_mono hi.norm ((integrable_heatKernel_sub hp p.2).mul_const B) ?_).trans_eq ?_)
      · intro y
        dsimp only
        rw [norm_mul,Real.norm_of_nonneg (heatKernel_nonneg _ _)]
        exact mul_le_mul_of_nonneg_left (hb y) (heatKernel_nonneg _ _)
      rw [integral_mul_const,integral_heatKernel_sub hp,one_mul]
    rw [integral_undef hi,norm_zero]
    exact hb0
  · simpa only [heatTest,h,ite_true] using hb p.2
  simp only [heatTest,ite_eq_right h.ne',backwardTest_zero h.le,norm_zero]
  exact hb0

include hu hm hc in
theorem square_read (hp : PredictableField F u) (hs : Square P S univ u)
    (hf : Measurable f) (hB : ∀ p, ‖f p‖ ≤ B) (hz : Measurable[F S] z) :
    ∃ J R, Measurable[F S] R ∧ PairAt D U S M f c u z J R := by
  have hv := read_pred hc hp hf
  have hi := (small_local hu hm hv (backward_sq hc hp hs hf hB) a).some
  obtain ⟨J,hJ,ha,_⟩ := (D.exists_compensated_iff (part_pred hu measurableSet_Ioc hv)).mpr
    hi.cost_finite
  exact ⟨J,fun ω => z ω + J S ω - tailRead a S U M c u f ω,
    (hz.add (ha S)).sub (drift_read_meas (backward_pred hc hp hf) a S M hu),
    hJ,ae_of_all _ fun _ => rfl⟩

include hu hb hm hc in
theorem square_law (hp : PredictableField F u) (hs : Square P S univ u)
    (hk : RegularKernel K) (hz : KnownRead P F S Z) :
    ∃ J R, ScalarFamily D S U M c u K Z J R ∧ ReadLaw P R := by
  classical
  have ex (φ : ℝ → ℝ) : ∃ J R, BTest φ → Measurable[F S] R ∧
      PairAt D U S M (K φ) c u (Z φ) J R := by
    by_cases hf : BTest φ
    · obtain ⟨B,hB⟩ := hf.2
      obtain ⟨J,R,h⟩ := square_read D hu hm hc hp hs (hk.meas hf.1) (hk.bound hB) (hz.1 φ hf)
      exact ⟨J,R,fun _ => h⟩
    exact ⟨0,0,fun h' => (hf h').elim⟩
  choose J R he using ex
  refine ⟨J,R,he,scalar_law_base D hb hc hp hs hk hz he ?_⟩
  intro g φ B hf
  obtain ⟨I,_,_,hi,_⟩ := square_read D hu hm hc hp hs (f := fun _ => B)
    measurable_const (fun _ => le_rfl) (z := fun _ => 0) measurable_const
  exact Compensated.dominated (fun n => (he _ ⟨hf.meas n,B,hf.bound n⟩).2.1)
    (he φ ⟨hf.target,B,hf.upper⟩).2.1 hi.localCost
    (fun n => noise_bound (hk.bound (hf.bound n)) S U M c u)
    (fun z => (regular_noise hk S U M c u z).limit hf) S

end Unified.Theory10
