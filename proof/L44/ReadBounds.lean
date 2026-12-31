import L44.GateOrder

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} {q r : Ω × ℝ≥0 × ℝ → ℝ}

abbrev Test := ℝ≥0 × ℝ → ℝ

def damp (d : ℝ) (S : ℝ≥0) (p : ℝ≥0 × ℝ) : ℝ :=
  Real.exp (-d * ((S - p.1 : ℝ≥0) : ℝ))

def damped (d : ℝ) (S : ℝ≥0) (f : Test) (p : ℝ≥0 × ℝ) : ℝ :=
  damp d S p * f p

theorem damped_now (d : ℝ) (S : ℝ≥0) (f : Test) (x : ℝ) :
    damped d S f (S,x) = f (S,x) := by simp [damped,damp]

theorem damped_meas (d : ℝ) (S : ℝ≥0) {f : Test} (hf : Measurable f) :
    Measurable (damped d S f) := by
  have h : Measurable (damp d S) := by unfold damp; fun_prop
  exact h.mul hf

theorem damped_bound {d : ℝ} (hd : 0 ≤ d) (S : ℝ≥0) {f : Test}
    (hb : ∀ p, ‖f p‖ ≤ 1) (p : ℝ≥0 × ℝ) : ‖damped d S f p‖ ≤ 1 := by
  unfold damped damp
  rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hd) (NNReal.coe_nonneg _)))).trans (hb _)

structure TestPair (f g : Test) : Prop where
  fm : Measurable f
  gm : Measurable g
  fb : ∀ p, ‖f p‖ ≤ 1
  gb : ∀ p, ‖g p‖ ≤ 1
  le : ∀ p, 0 ≤ f p ∧ f p ≤ g p

theorem TestPair.with_damp {d : ℝ} (hd : 0 ≤ d) (S : ℝ≥0) {f g : Test}
    (h : TestPair f g) : TestPair (damped d S f) (damped d S g) := by
  refine ⟨damped_meas _ _ h.fm,damped_meas _ _ h.gm,damped_bound hd S h.fb,
    damped_bound hd S h.gb,?_⟩
  intro p
  have h0 : 0 ≤ damp d S p := (Real.exp_pos _).le
  exact ⟨mul_nonneg h0 (h.le p).1,mul_le_mul_of_nonneg_left (h.le p).2 h0⟩

theorem window_tests (V : Theory10.Window) (S : ℝ≥0) {φ : ℝ → ℝ}
    (hm : Measurable φ) (hb : ∀ y, ‖φ y‖ ≤ 1) (hn : ∀ y, 0 ≤ φ y) :
    TestPair (V.test Wiener S φ) (heatTest S φ) := by
  refine ⟨V.test_meas Wiener S hm,heatTest_meas S hm,
    V.test_bound Wiener S hb,heatTest_bound S hm hb,?_⟩
  intro p
  rcases lt_trichotomy p.1 S with ht|ht|ht
  · rw [V.test_density Wiener Wiener_brownian ht φ,heatTest,ite_eq_right ht.ne,backwardTest]
    have hg := (integrable_heatKernel_sub (sub_pos.mpr (NNReal.coe_lt_coe.mpr ht)) p.2).mul_bdd
      hm.aestronglyMeasurable (ae_of_all _ hb)
    have hx (x : ℝ) := mul_nonneg (V.density_nonneg Wiener (Theory10.Window.lag p S) x) (hn x)
    refine ⟨integral_nonneg hx,integral_mono_of_nonneg (ae_of_all _ hx) hg ?_⟩
    filter_upwards with x
    exact mul_le_mul_of_nonneg_right (V.density_le Wiener (Theory10.Window.lag p S) x) (hn x)
  · rw [Theory10.Window.test,heatTest,ite_eq_left ht,ite_eq_left ht]
    by_cases h : p.2 ∈ V.V
    · rw [indicator_of_mem h]
      exact ⟨hn _,le_rfl⟩
    rw [indicator_of_notMem h]
    exact ⟨le_rfl,hn _⟩
  rw [Theory10.Window.test,heatTest,ite_eq_right ht.ne',ite_eq_right ht.ne',ite_eq_right ht.not_gt,
    backwardTest_zero ht.le]
  exact ⟨le_rfl,le_rfl⟩

theorem ring_tests (I : ℝ × ℝ) (S : ℝ≥0) {E : Set ℝ} (hE : E ∈ ringSets) :
    TestPair ((openInterval I).test Wiener S (oneSet E)) (heatTest S (oneSet E)) := by
  apply window_tests _ _ (one_test (ring_meas hE)).1 (one_bound E)
  intro y
  by_cases h : y ∈ E <;> simp [oneSet,h]

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.damped_now
#print axioms Unified.DotTakeover.L44.TestPair.with_damp
#print axioms Unified.DotTakeover.L44.window_tests
#print axioms Unified.DotTakeover.L44.ring_tests
