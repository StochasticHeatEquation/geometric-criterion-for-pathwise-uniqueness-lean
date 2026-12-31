import Unified.Local18.RealUpper

/-!
The first-crossing sum in interval-power-survival-proof, at t = 1.
At stage n keep both the probability spent and the potential
T q^n m_n on paths still alive. No pathwise limit at the terminal
time is required, only the terminal conditional first moment.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Unified.Local18

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem event_budget {A E : Set Ω} {Z : Ω → ℝ} {c : ℝ}
    (me : MeasurableSet E) (hc : 0 ≤ c) (hz : ∀ᵐ ω ∂P.restrict A, 0 ≤ Z ω)
    (iz : IntegrableOn Z A P) (cross : ∀ᵐ ω ∂P.restrict A, ω ∈ E → 1 ≤ c * Z ω) :
    P.real E ≤ P.real Aᶜ + c * ∫ ω in A, Z ω ∂P := by
  have p := mul_meas_ge_le_integral_of_nonneg
    (hz.mono fun ω h => mul_nonneg hc h) (iz.const_mul c) 1
  rw [one_mul, integral_const_mul] at p
  refine (measureReal_mono (show E ⊆ Aᶜ ∪ (E ∩ A) by grind)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  rw [← measureReal_restrict_apply me]
  refine le_trans ?_ p
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  exact cross

/-- m n is the expectation of the restart heat mass restricted to
alive n. Z n is the stopped heat test at the first crossing or step end.
D q^n is the reciprocal barrier. -/
structure CrossingSteps (P : Measure Ω) (Y : Ω → ℝ) (seed D q θ : ℝ) where
  alive : ℕ → Set Ω
  start : alive 0 = univ
  meas : ∀ n, MeasurableSet (alive n)
  m : ℕ → ℝ
  init : m 0 ≤ seed
  Z : ℕ → Ω → ℝ
  nonneg : ∀ n, ∀ᵐ ω ∂P.restrict (alive n), 0 ≤ Z n ω
  integ : ∀ n, IntegrableOn (Z n) (alive n) P
  stop : ∀ n, ∫ ω in alive n, Z n ω ∂P ≤ m n
  exit : ∀ n, ∀ᵐ ω ∂P.restrict (alive n), ω ∉ alive (n+1) → 1 ≤ D * q^n * Z n ω
  contract : ∀ n, m (n+1) ≤ θ * m n
  terminal : ∀ n, ∫ ω in alive n, Y ω ∂P ≤ m n

def crossingCost (D q θ : ℝ) := D / (1 - q*θ)

theorem crossingCost_pos {D q θ : ℝ} (hd : 0 < D) (ht : q * θ < 1) :
    0 < crossingCost D q θ := div_pos hd (sub_pos.mpr ht)

variable {Y : Ω → ℝ} {seed D q θ : ℝ}

theorem crossing_budget (s : CrossingSteps P Y seed D q θ) (hd : 0 < D)
    (hq : 1 < q) (ht : q * θ < 1) (n : ℕ) :
    P.real (s.alive n)ᶜ + crossingCost D q θ * q^n * s.m n ≤ crossingCost D q θ * seed := by
  let T := crossingCost D q θ
  have pt : 0 < T := crossingCost_pos hd ht
  have pq : 0 < q := by linarith
  have idt : T * (1 - q*θ) = D := div_mul_cancel₀ _ (sub_pos.mpr ht).ne'
  induction n with
  | zero =>
    simpa [s.start, T] using mul_le_mul_of_nonneg_left s.init pt.le
  | succ n ih =>
    have u := event_budget (s.meas (n+1)).compl
      (by positivity : 0 ≤ D * q^n) (s.nonneg n) (s.integ n) (s.exit n)
    refine (add_le_add (u.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (s.stop n) (by positivity))))
      (mul_le_mul_of_nonneg_left (s.contract n) (show 0 ≤ T * q^(n+1) by positivity))).trans ?_
    apply le_trans _ ih
    change _ + T * q^(n+1) * _ ≤ _ + T * q^n * _
    rw [pow_succ]
    have e := congrArg (fun z => z * q^n * s.m n) idt
    linarith only [e]

theorem crossing_survival (s : CrossingSteps P Y seed D q θ) (hd : 0 < D)
    (hq : 1 < q) (ht : q * θ < 1) (my : Measurable Y) (iy : Integrable Y P)
    (hy : ∀ ω, 0 ≤ Y ω) :
    P.real {ω | 0 < Y ω} ≤ crossingCost D q θ * seed := by
  let T := crossingCost D q θ
  have pt : 0 < T := crossingCost_pos hd ht
  have pq : 0 < q := by linarith
  let E := fun n : ℕ => {ω | 1 ≤ T * q^n * Y ω}
  have mono : Monotone E := by
    intro i j hij ω hω
    exact le_trans hω (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le hij) pt.le) (hy ω))
  have sub : {ω | 0 < Y ω} ⊆ ⋃ n, E n := by
    intro ω hω
    have pw : 0 < T * Y ω := mul_pos pt hω
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1 / (T * Y ω)) hq
    refine mem_iUnion.mpr ⟨n, ?_⟩
    change 1 ≤ T * q^n * Y ω
    rw [mul_comm T, mul_assoc]
    exact ((div_lt_iff₀ pw).mp hn).le
  have lim := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
    (tendsto_measure_iUnion_atTop (μ := P) mono)
  refine (measureReal_mono sub).trans (le_of_tendsto lim (Eventually.of_forall ?_))
  intro n
  have me : MeasurableSet (E n) := measurableSet_le measurable_const (measurable_const.mul my)
  have u := event_budget (A := s.alive n) me (by positivity : 0 ≤ T * q^n)
    (ae_of_all _ hy) iy.integrableOn (ae_of_all _ fun _ h => h)
  exact u.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (s.terminal n)
    (by positivity : 0 ≤ T * q^n))).trans (crossing_budget s hd hq ht n))

end Unified.Local18
