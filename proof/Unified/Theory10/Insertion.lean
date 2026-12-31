import Unified.Theory10.Read

open MeasureTheory ProbabilityTheory Set Filter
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

/-- The mark at a finite insertion time uses the predictable density. The
inserted measure enters the density convolution only at strictly later
times. A time equal to infinity represents an absent impulse. -/
structure Inserts (F : Filtration ℝ≥0 m) (n : ℕ) where
  time : Fin n → Ω → WithTop ℝ≥0
  stop : ∀ i, IsStoppingTime F (time i)
  mass : Fin n → Ω → FiniteMeasure ℝ
  known : ∀ i, Measurable[(stop i).measurableSpace] (mass i)

variable {n : ℕ} (I : Inserts F n)

def beforeInput (I : Inserts F n) (G : Ω → ℝ × ℝ → ℝ)
    (flow : WithTop ℝ≥0 → FiniteMeasure ℝ → ℝ × ℝ → ℝ) (ω : Ω) (p : ℝ × ℝ) : ℝ :=
  G ω p + ∑ i, if I.time i ω < (p.1.toNNReal : WithTop ℝ≥0)
    then flow (I.time i ω) (I.mass i ω) p else 0

def impulseRead (T : ℝ≥0) (I : Inserts F n)
    (φ : WithTop ℝ≥0 → FiniteMeasure ℝ → ℝ) (ω : Ω) : ℝ :=
  ∑ i, if I.time i ω ≤ (T : WithTop ℝ≥0) then φ (I.time i ω) (I.mass i ω) else 0

omit [F.IsRightContinuous] in
theorem impulse_split (T : ℝ≥0) (φ : WithTop ℝ≥0 → FiniteMeasure ℝ → ℝ) (ω : Ω) :
    impulseRead T I φ ω =
      (∑ i, if I.time i ω < (T : WithTop ℝ≥0) then φ (I.time i ω) (I.mass i ω) else 0) +
      ∑ i, if I.time i ω = (T : WithTop ℝ≥0) then φ T (I.mass i ω) else 0 := by
  rw [impulseRead,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rcases lt_trichotomy (I.time i ω) (T : WithTop ℝ≥0) with h|h|h
  · rw [ite_eq_left h.le,ite_eq_left h,ite_eq_right h.ne,add_zero]
  · rw [h,ite_eq_left le_rfl,ite_eq_right (lt_irrefl _),ite_eq_left rfl,zero_add]
  · rw [ite_eq_right h.not_ge,ite_eq_right h.not_gt,ite_eq_right h.ne',zero_add]

include hu hb hm hc in
/-- Equality of the pre-insertion scalar formulas suffices at a fixed
deterministic terminal time, including a possible atom at that time. -/
theorem insertion_states (hr : M ≤ R)
    (flow : WithTop ℝ≥0 → FiniteMeasure ℝ → ℝ × ℝ → ℝ)
    (hx : Capped D A T U M c u (beforeInput I G flow))
    (hy : Capped D A T U R c v (beforeInput I G flow))
    (φ : WithTop ℝ≥0 → FiniteMeasure ℝ → ℝ)
    (B : Ω → ℝ≥0 × ℝ → ℝ → ℝ)
    (h : testPred F (scalarRead B u)) (hf : testSquare P T U (scalarRead B u))
    (k : testPred F (scalarRead B v)) (kg : testSquare P T U (scalarRead B v))
    {J K : ℝ≥0 → Ω → ℝ}
    (hj : Compensated D (markPart T U (Ioc 0 M) (scalarRead B u)) J)
    (hk : Compensated D (markPart T U (Ioc 0 R) (scalarRead B v)) K)
    {X Y Z : Ω → ℝ}
    (ex : ∀ᵐ ω ∂P, X ω = Z ω + J T ω - tailDrift a T U M (scalarRead B u) ω +
      impulseRead T I φ ω)
    (ey : ∀ᵐ ω ∂P, Y ω = Z ω + K T ω - tailDrift a T U R (scalarRead B v) ω +
      impulseRead T I φ ω) :
    X =ᵐ[capMeasure D (upperBand a T hu hb hm)] Y ∧
    (∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < firstMark D hu hb hm ω → X ω = Y ω) := by
  refine scalar_states D hu hb hm A hc hr hx hy B h hf k kg hj hk
    (Z := fun ω => Z ω + impulseRead T I φ ω) ?_ ?_
  · filter_upwards [ex] with ω he
    rw [he]
    ring
  filter_upwards [ey] with ω he
  rw [he]
  ring

end Unified.Theory10
#print axioms Unified.Theory10.insertion_states
