import Unified.Local16.HitOscillationWeight14
import Unified.FlowMeasurable
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace SHEG14.FirstHit
open Unified Unified.Local16
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P]
    {X Y : Paths.Process Ω} {s1 : ℝ≥0} {n : ℕ} {v : Fin n → ℝ≥0}
    {x q R η τ k a H0 c0 C0 C1 A0 : ℝ}

def innerBall (x R q : ℝ) := Metric.ball x (R*Real.sqrt q/2)
def outerBall (x R q : ℝ) := Metric.ball x (3*R*Real.sqrt q/4)
def fullBall (x R q : ℝ) := Metric.ball x (R*Real.sqrt q)

def sampleE (Y : Paths.Process Ω) (s1 : ℝ≥0) (x q k a H0 c0 C0 : ℝ) : Set Ω :=
  {ω | HeatStart.evolve (Y s1 ω) (H0*q) x ≤ C0*q^k ∧
    c0*q^a ≤ obs Y s1 (Metric.ball x (Real.sqrt q)) ω}

def sampleG (Y : Paths.Process Ω) (v : ℝ≥0) (x q R η k C1 : ℝ) : Set Ω :=
  {ω | obs Y v (fullBall x R q) ω ≤ C1*η ∧
    HeatStart.evolve (Y v ω) (2*q) x ≤ C1*q^k}

def sampleW (X Y : Paths.Process Ω) (v : Fin n → ℝ≥0) (x R q : ℝ)
    (i : Fin n) (ω : Ω) := normalized X Y (v i) (testOne (innerBall x R q)) ω

def sampleH (X Y : Paths.Process Ω) (s1 : ℝ≥0) (v : Fin n → ℝ≥0)
    (x q R η τ k a H0 c0 C0 C1 A0 : ℝ) (i : Fin n) : Set Ω :=
  (sampleE Y s1 x q k a H0 c0 C0 ∩ sampleG Y (v i) x q R η k C1) ∩
    {ω | ENNReal.ofReal (A0*η*τ^(-a)) < sampleW X Y v x R q i ω}

theorem evolve_meas (hy : Adapted F Y) (s : ℝ≥0) (r x : ℝ) :
    Measurable[F s] (fun ω => HeatStart.evolve (Y s ω) r x) :=
  Absorption.joint_heat.comp (f:=fun ω => (Y s ω,r,x)) ((hy s).prodMk measurable_const)

theorem sampleE_meas (hy : Adapted F Y) :
    MeasurableSet[F s1] (sampleE Y s1 x q k a H0 c0 C0) :=
  (measurableSet_le (evolve_meas hy s1 (H0*q) x) measurable_const).inter
    (measurableSet_le measurable_const (obs_meas hy Metric.isOpen_ball.measurableSet))

theorem sampleG_meas (hy : Adapted F Y) (s : ℝ≥0) :
    MeasurableSet[F s] (sampleG Y s x q R η k C1) :=
  (measurableSet_le (obs_meas hy Metric.isOpen_ball.measurableSet) measurable_const).inter
    (measurableSet_le (evolve_meas hy s (2*q) x) measurable_const)

theorem sampleH_meas (hx : Adapted F X) (hy : Adapted F Y)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hvs : ∀ i, s1 ≤ v i) (i : Fin n) :
    MeasurableSet[F (v i)] (sampleH X Y s1 v x q R η τ k a H0 c0 C0 C1 A0 i) := by
  exact ((F.mono (hvs i) _ (sampleE_meas hy)).inter (sampleG_meas hy (v i))).inter
    (measurableSet_lt measurable_const
      (norm_meas hx hy ho (s:=v i) (measurable_const.indicator Metric.isOpen_ball.measurableSet)))

theorem sample_first_threshold {ω : Ω} {i : Fin n}
    (h : ω ∈ first (sampleH X Y s1 v x q R η τ k a H0 c0 C0 C1 A0) i) :
    ENNReal.ofReal (A0*η*τ^(-a)) ≤ sampleW X Y v x R q i ω := h.1.2.le

/-- Sampling convention's finite deterministic grid. -/
def sampleGrid (s1 q Δ : ℝ≥0) (n : ℕ) (i : Fin n) :=
  s1+q+(i.val:ℝ≥0)*Δ

def sampleTerminal (s1 q τ : ℝ≥0) := s1+q+2*τ

theorem sampleGrid_mono (s1 q Δ : ℝ≥0) (n : ℕ) : Monotone (sampleGrid s1 q Δ n) := by
  intro i j hij
  have hij' : (i.val:ℝ≥0) ≤ (j.val:ℝ≥0) := Nat.cast_le.mpr (Fin.le_iff_val_le_val.mp hij)
  exact add_le_add_right (mul_le_mul_of_nonneg_right hij' (show 0 ≤ Δ from bot_le)) _

theorem sampleGrid_range (s1 q Δ τ : ℝ≥0) {n : ℕ} (hn : (n:ℝ≥0)*Δ ≤ τ)
    (i : Fin n) :
    s1+q ≤ sampleGrid s1 q Δ n i ∧ sampleGrid s1 q Δ n i ≤ sampleTerminal s1 q τ ∧
    (τ:ℝ) ≤ (sampleTerminal s1 q τ - sampleGrid s1 q Δ n i : ℝ≥0) ∧
      ((sampleTerminal s1 q τ - sampleGrid s1 q Δ n i : ℝ≥0):ℝ) ≤ 2*(τ:ℝ) := by
  have hmul : (i.val:ℝ≥0)*Δ ≤ τ := (mul_le_mul_of_nonneg_right
    (by exact_mod_cast i.isLt.le) (show 0 ≤ Δ from bot_le)).trans hn
  have hterm : sampleGrid s1 q Δ n i ≤ sampleTerminal s1 q τ := by
    unfold sampleGrid sampleTerminal
    exact add_le_add_right (hmul.trans (by rw [two_mul]; exact le_self_add)) _
  refine ⟨le_self_add,hterm,?_⟩
  rw [NNReal.coe_sub hterm]
  unfold sampleGrid sampleTerminal
  push_cast
  constructor <;> linarith [show (i.val:ℝ)*(Δ:ℝ) ≤ τ by exact_mod_cast hmul,Δ.coe_nonneg,
    show 0 ≤ (i.val:ℝ)*(Δ:ℝ) by positivity]

end SHEG14.FirstHit
#print axioms SHEG14.FirstHit.sampleH_meas
#print axioms SHEG14.FirstHit.sampleGrid_range
