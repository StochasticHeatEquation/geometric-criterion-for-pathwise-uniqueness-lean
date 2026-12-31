import Unified.Theory10.CapIdentify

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
variable {N : ℕ → Ω → FiniteMeasure ℝ}
namespace Window
variable (V : Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)

theorem exit_null (q : Lag) : V.trans W q V.Vᶜ = 0 := by
  rw [V.trans_eval W q V.opened.measurableSet.compl]
  have he : endpoint q ⁻¹' V.Vᶜ ∩ V.live q = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro w hw
    exact hw.1 ((V.live_iff q w).mp hw.2 _ le_rfl)
  rw [he,measure_empty]

theorem outside_test (S : ℝ≥0) : V.test W S (oneSet V.Vᶜ) = 0 := by
  funext p
  unfold test
  split
  · by_cases hp : p.2 ∈ V.V <;> simp [oneSet,hp]
  split
  · simp only [oneSet,integral_indicator_one V.opened.measurableSet.compl,Measure.real,
      V.exit_null W,ENNReal.toReal_zero,Pi.zero_apply]
  rfl

/-- Concentration on the open killing window, including at lag zero. -/
theorem cap_support (hz : Z (oneSet V.Vᶜ) = 0)
    (hy : CapState D S U M c u (V.test W S) Z Y) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂(Y ω).toMeasure, x ∈ V.V := by
  obtain ⟨J,hj⟩ := hy _ (one_test V.opened.measurableSet.compl)
  rw [V.outside_test W,hz] at hj
  have zero : PairAt D U S M 0 c u 0 0 0 := by
    have e : scalarRead (backward c (0 : ℝ≥0 × ℝ → ℝ)) u = 0 := by
      ext ω p
      simp [scalarRead,backward]
    unfold PairAt
    rw [e]
    have ez : markPart S U (Ioc 0 M) (0 : Ω → ℝ≥0 × ℝ → ℝ) = 0 := by
      ext z
      simp [markPart]
    rw [ez]
    exact ⟨Compensated.zero D,ae_of_all _ fun ω => by simp [tailDrift]⟩
  filter_upwards [version_eq D hj zero] with ω hw
  simp only [evaluate,pair,oneSet,integral_indicator_one V.opened.measurableSet.compl,
    Measure.real,Pi.zero_apply] at hw
  exact ae_iff.mpr ((ENNReal.toReal_eq_zero_iff _).mp hw |>.resolve_right (measure_ne_top _ _))

def Supported (P : Measure Ω) (X N : ℕ → Ω → FiniteMeasure ℝ)
    (σ : ℕ → Ω → WithTop ℝ≥0) (S : ℝ≥0) : Prop :=
  (∀ᵐ ω ∂P, ∀ i, (X i ω).toMeasure ≤ (N i ω).toMeasure ∧
    ∀ᵐ x ∂(X i ω).toMeasure, x ∈ V.V) ∧
  ∀ᵐ ω ∂P, (stateAt σ S X ω).toMeasure ≤ (stateAt σ S N ω).toMeasure ∧
    ∀ᵐ x ∂(stateAt σ S X ω).toMeasure, x ∈ V.V

theorem supported (hz : Z (oneSet V.Vᶜ) = 0)
    (hx : CapFormulas D S U c H X (V.test W S) Z)
    (he : ∀ᵐ ω ∂P, ∀ i, (X i ω).toMeasure ≤ (N i ω).toMeasure)
    (σ : ℕ → Ω → WithTop ℝ≥0) : V.Supported P X N σ S := by
  have hs (i : ℕ) : CapState D S U (i+1 : ℝ) c (H i) (V.test W S) Z (X i) := by
    rintro φ ⟨hf,B,hB⟩
    exact hx φ hf B hB i
  have ha := fun i => (ae_all_iff.mp he i).and (V.cap_support D W hz (hs i))
  exact ⟨ae_all_iff.mpr ha,state_relation σ S (fun μ ν : FiniteMeasure ℝ =>
    μ.toMeasure ≤ ν.toMeasure ∧ ∀ᵐ x ∂μ.toMeasure, x ∈ V.V) ha⟩

end Window
end Unified.Theory10
