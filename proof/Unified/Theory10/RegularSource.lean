import Unified.Theory10.RegularRead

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

def KnownRead (P : Measure Ω) (F : Filtration ℝ≥0 m) (S : ℝ≥0)
    (Z : (ℝ → ℝ) → Ω → ℝ) : Prop :=
  (∀ φ, BTest φ → Measurable[F S] (Z φ)) ∧ ∀ᵐ ω ∂P, RegularRead (fun φ => Z φ ω)

theorem regular_mass (h : RegularKernel K) (r : ℝ≥0) (μ : FiniteMeasure ℝ) :
    RegularRead (fun φ => massRead (K φ) r μ) :=
  (h.comp (p := fun x => (r,x)) measurable_prodMk_left).avg μ.toMeasure

omit [F.IsRightContinuous] in
theorem known_density (h : RegularKernel K) (hS : S ≤ T)
    (hξ : Measurable[F 0] ξ) (hq : Density F P T q) :
    KnownRead P F S (densityStart S K ξ q) := by
  constructor
  · rintro φ ⟨hf,B,hB⟩
    exact (start_meas S hξ (h.meas hf)).add (source_meas hS hq (h.meas hf) (h.bound hB))
  filter_upwards [hq.mass] with ω hw
  exact (regular_mass h 0 (ξ ω)).plus (h.integral (hw.mono_measure (box_mono hS univ)))

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem regular_impulses (h : RegularKernel K) (I : Inserts F n) (S : ℝ≥0) (ω : Ω) :
    RegularRead (fun φ => impulseRead S I (impulseTest (K φ)) ω) := by
  classical
  unfold impulseRead
  generalize (Finset.univ : Finset (Fin n)) = d
  induction d using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero_regular
  | insert i d hi ih =>
    simp only [Finset.sum_insert hi]
    by_cases he : I.time i ω ≤ (S : WithTop ℝ≥0)
    · simp only [he,ite_true]
      exact (regular_mass h _ _).plus ih
    simp only [ite_eq_right he,zero_add]
    exact ih

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem known_insert (h : RegularKernel K) (I : Inserts F n) (S : ℝ≥0)
    (hξ : Measurable[F 0] ξ) : KnownRead P F S (insertStart S K ξ I) := by
  refine ⟨fun φ hf => (start_meas S hξ (h.meas hf.1)).add (impulse_meas I (h.meas hf.1) S),?_⟩
  exact ae_of_all _ fun ω => (regular_mass h 0 (ξ ω)).plus (regular_impulses h I S ω)

def adjusted (a : Index) (S : ℝ≥0) (U : Set ℝ) (M : ℝ) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ) (Z : (ℝ → ℝ) → Ω → ℝ) (φ : ℝ → ℝ) (ω : Ω) :=
  Z φ ω - tailDrift a S U M (scalarRead (backward c (K φ)) u) ω

include hb hc in
omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem adjusted_regular (h : RegularKernel K) (hz : KnownRead P F S Z)
    (hp : PredictableField F u) (hs : Square P S univ u) (a : Index) (M : ℝ) :
    ∀ᵐ ω ∂P, RegularRead (fun φ => adjusted a S U M c u K Z φ ω) := by
  have hi : IsFiniteMeasure (box S U) := finite_box hb S
  have hi' := backward_sq (U := U) hc hp hs (measurable_const (a := (1:ℝ)))
    (fun _ => le_rfl)
  filter_upwards [hz.2,hi'] with ω hw hw'
  have hcu : Integrable (fun p : ℝ≥0 × ℝ => c p.1 ω p.2 * u p.1 ω p.2) (box S U) := by
    refine (hw'.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).congr ?_
    filter_upwards with p
    simp only [vecTest,stateRead,backward,smul_eq_mul,mul_one]
  simpa only [adjusted,tailDrift,scalarRead,backward,smul_eq_mul,sub_eq_add_neg,
    neg_mul,box] using hw.plus ((h.integral hcu).times (-(∫ z in Ioi M, z ∂marks a)))

end Unified.Theory10
