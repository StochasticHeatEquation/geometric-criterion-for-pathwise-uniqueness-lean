import Unified.Local17.LateTerminal
import Unified.Local17.WeakHeat

open Unified
open MeasureTheory Set Filter SheTheorem ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.Local17.Physical


universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {p : Measure Ω} {G : Filtration ℝ≥0 m}
    {X : Paths.Process Ω} {K : Law} {k b M C D r : ℝ} {F : Filtration ℕ m}

/-- A deterministic enumeration of the centers from every grid. -/
def cellEnum (b : ℝ) : ℕ → Σ n, Fin (Cover11.number b n) := by
  letI : Nonempty (Σ n, Fin (Cover11.number b n)) := ⟨⟨0,⟨0,Nat.succ_pos _⟩⟩⟩
  exact (exists_surjective_nat _).choose

theorem cellEnum_onto (b : ℝ) : Function.Surjective (cellEnum b) := by
  let _ : Nonempty (Σ n, Fin (Cover11.number b n)) := ⟨⟨0,⟨0,Nat.succ_pos _⟩⟩⟩
  exact (exists_surjective_nat _).choose_spec

def visitCenter (b : ℝ) (j : ℕ) : ℝ :=
  Cover11.center b (cellEnum b j).1 (cellEnum b j).2

def visitEvent (k b M : ℝ) (X : Paths.Process Ω) (i j : ℕ) : Set Ω :=
  levels k b X (visitCenter b j) i ⁻¹' lateBox M

theorem visitEvent_meas (ad : Adapted G X) (past : ∀ i, F i = G (1-b^i).toNNReal)
    (i j : ℕ) : MeasurableSet[F i] (visitEvent k b M X i j) := by
  rw [past]
  exact (ad _) ((focus_meas _ _ _) (lateBox_meas _))

theorem visitCenter_inside (hb : b ∈ Ioo (0:ℝ) 1) (i j : ℕ) :
    Ioo (visitCenter b j - Cover11.width b i) (visitCenter b j + Cover11.width b i)
      ⊆ Ioo (-2) 2 :=
  late_window_inside hb (Cover11.center_mem hb.1 _ _) i

omit m in
theorem visitEvent_iff (hb : b ∈ Ioo (0:ℝ) 1) (i : ℕ) (ω : Ω) :
    qualifies b M (levels k b X) i ω ↔ ∃ j, ω ∈ visitEvent k b M X i j := by
  constructor
  · rintro ⟨n,j,h,_⟩
    obtain ⟨a,ha⟩ := cellEnum_onto b ⟨n,j⟩
    use a
    unfold visitEvent visitCenter
    rw [ha]
    exact h
  · rintro ⟨j,hj⟩
    exact ⟨(cellEnum b j).1,(cellEnum b j).2,hj,visitCenter_inside hb i j⟩

/-- Inputs for the countable selection step on the original filtration. -/
theorem actual_visits [IsProbabilityMeasure p]
    {α γ : ℝ} (actual : actualLaw.{v} K α γ) (hk : k = powerIndex α γ)
    {u : Paths.Field Ω} (hX : realizedHeat K α (Cover11.translated 0) p G X u)
    (past : ∀ i, F i = G (1-b^i).toNNReal)
    (hb : b ∈ Ioo (0:ℝ) 1)
    (hm : 0 < M) (hc : 0 ≤ C) (hd : 0 ≤ D) (hr : r ∈ Icc (Real.sqrt b) 1)
    (off : ∀ μ ∉ box Y Z M, act (transition K k b) V μ ≤ b ^ (3/2:ℝ) * V μ)
    (hg : ∀ n : ℕ, ∀ μ, (act (transition K k b))^[n] V μ ≤ C * r^n * V μ)
    {U : Set FM} (hu : MeasurableSet U) {S : Ω → Set ℝ}
    (readout : ∀ n j, Cover11.hit S (Cover11.window b n j) =ᵐ[p]
      (fun ω => focus (b^n) k (Cover11.center b n j) (X 1 ω)) ⁻¹' U)
    (upper : ∀ μ, K 1 μ U ≤ ENNReal.ofReal (D * lateV μ)) :
    (∀ i j, MeasurableSet[F i] (visitEvent k b M X i j)) ∧
    ∀ᵐ ω ∂p, ω ∈ Cover11.hit S (Icc (-1) 1) →
      ∃ᶠ i in atTop, ∃ j, ω ∈ visitEvent k b M X i j := by
  subst k
  have h := centered_visits hb (actual_scaling actual) hX.1.adapted hX.2.2.1 past hX.1.initial
    (fun μ => ((actual_states actual).1 μ).heat b ⟨hb.1,hb.2.le⟩)
    hm hc hd hr off hg hu readout upper
  refine ⟨visitEvent_meas hX.1.adapted past,?_⟩
  filter_upwards [h] with ω hω hi
  exact (hω hi).mono fun i h => (visitEvent_iff hb i ω).mp h

end Unified.Local17.Physical

#check Unified.Local17.Physical.cellEnum
#print axioms Unified.Local17.Physical.cellEnum
#check Unified.Local17.Physical.cellEnum_onto
#print axioms Unified.Local17.Physical.cellEnum_onto
#check Unified.Local17.Physical.visitCenter
#print axioms Unified.Local17.Physical.visitCenter
#check Unified.Local17.Physical.visitEvent
#print axioms Unified.Local17.Physical.visitEvent
#check Unified.Local17.Physical.visitEvent_meas
#print axioms Unified.Local17.Physical.visitEvent_meas
#check Unified.Local17.Physical.visitCenter_inside
#print axioms Unified.Local17.Physical.visitCenter_inside
#check Unified.Local17.Physical.visitEvent_iff
#print axioms Unified.Local17.Physical.visitEvent_iff
#check Unified.Local17.Physical.actual_visits
#print axioms Unified.Local17.Physical.actual_visits
