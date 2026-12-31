import Unified.Theory14.Counts
import Unified.Theory14.Flow
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Martingale.Convergence

open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
namespace Unified.Theory14

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {d n : ℕ} {M : Type*} {l : ℝ}

/-- Appending one point in one cell suffices, even for unbounded counts. -/
theorem antitone_of_increment {u : (Fin n → ℕ) → ℝ}
    (step : ∀ k i, u (k + Pi.single i 1) ≤ u k) : Antitone u := by
  have one (k : Fin n → ℕ) (i : Fin n) (t : ℕ) : u (k + Pi.single i t) ≤ u k := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Pi.single_add, ← add_assoc]
      exact (step _ i).trans ih
  intro k k' h
  let v : Fin n → ℕ := fun i => k' i - k i
  have many (s : Finset (Fin n)) : u (k + ∑ i ∈ s, Pi.single i (v i)) ≤ u k := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, add_comm (Pi.single i (v i) : Fin n → ℕ), ← add_assoc]
      exact (one _ i _).trans ih
  have eq : k + ∑ i : Fin n, Pi.single i (v i) = k' := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, v, Nat.add_sub_of_le (h j)]
  exact eq ▸ many Finset.univ

/-- A simultaneous finite schedule for two samples. The conditional laws
are fixed, but the schedule may depend on the pair of samples. -/
def Scheduled (S : Scheme d M) (start : State d) (μ ν : Measure (State d)) : Prop :=
  ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (Q : Measure Ξ) (U W : Ξ → State d),
    IsProbabilityMeasure Q ∧ Measurable U ∧ Measurable W ∧
    Q.map U = μ ∧ Q.map W = ν ∧
    ∀ᵐ p ∂Q, ∃ (es : List (Scheme.Event d M)) (tail : State d →o State d),
      U p = tail (S.run false start es) ∧ W p = tail (S.run true start es)

theorem scheduled_test {S : Scheme d M} {start : State d} {μ ν : Measure (State d)}
    (h : Scheduled S start μ ν) (hl : 0 < l) (x : State d) :
    (∫ z, test l x z ∂ν) ≤ ∫ z, test l x z ∂μ := by
  obtain ⟨Ξ, mΞ, Q, U, W, hQ, hU, hW, rfl, rfl, hs⟩ := h
  rw [integral_map hW.aemeasurable (measurable_test l x).aestronglyMeasurable,
    integral_map hU.aemeasurable (measurable_test l x).aestronglyMeasurable]
  refine integral_mono_ae
    (Integrable.of_bound ((measurable_test l x).comp hW).aestronglyMeasurable 1
      (ae_of_all _ fun p => bound_test hl x (W p)))
    (Integrable.of_bound ((measurable_test l x).comp hU).aestronglyMeasurable 1
      (ae_of_all _ fun p => bound_test hl x (U p))) ?_
  filter_upwards [hs] with p hp
  obtain ⟨es, tail, h₁, h₂⟩ := hp
  change test l x (W p) ≤ test l x (U p)
  rw [h₁, h₂]
  exact insertion S es tail start x hl

def countVec (C : Fin n → Ω → ℕ) (ω : Ω) : Fin n → ℕ := fun i => C i ω

def avgTest (P : Measure Ω) [IsProbabilityMeasure P] (C : Fin n → Ω → ℕ) (V : Ω → State d)
    (l : ℝ) (x : State d) (k : Fin n → ℕ) : ℝ :=
  ∫ z, test l x z ∂condDistrib V (countVec C) P k

variable {V : Ω → State d} {C : Fin n → Ω → ℕ}

theorem avg_bound (hl : 0 < l) (x : State d) (k : Fin n → ℕ) :
    ‖avgTest P C V l x k‖ ≤ 1 := by
  unfold avgTest
  apply (norm_integral_le_integral_norm _).trans
  have hi : Integrable (test l x) (condDistrib V (countVec C) P k) :=
    Integrable.of_bound (measurable_test l x).aestronglyMeasurable 1 (ae_of_all _ (bound_test hl x))
  simpa using integral_mono hi.norm (integrable_const 1) (bound_test hl x)

theorem test_int (P : Measure Ω) [IsProbabilityMeasure P]
    (hV : Measurable V) (hl : 0 < l) (x : State d) :
    Integrable (fun ω => test l x (V ω)) P :=
  Integrable.of_bound ((measurable_test l x).comp hV).aestronglyMeasurable 1
    (ae_of_all _ fun ω => bound_test hl x (V ω))

theorem projection (hV : Measurable V) (hl : 0 < l) (x : State d)
    (hc : ∀ i, Measurable (C i)) :
    P[fun ω => test l x (V ω) | MeasurableSpace.comap (countVec C) inferInstance] =ᵐ[P]
      fun ω => avgTest P C V l x (countVec C ω) :=
  condExp_ae_eq_integral_condDistrib (measurable_pi_iff.mpr hc : Measurable (countVec C))
    hV.aemeasurable (measurable_test l x).stronglyMeasurable (test_int P hV hl x)

/-- Nonnegative covariance at a fixed time, conditional on a construction of
the count-fibre couplings. No independence between successive stages is used. -/
theorem chain_of_schedules (S : Scheme d M) (start : State d) (hl : 0 < l)
    (x y : State d) (hV : Measurable V)
    (ℱ : Filtration ℕ m) (dim : ℕ → ℕ) (counts : ∀ r, Fin (dim r) → Ω → ℕ)
    (hc : ∀ r i, Measurable (counts r i)) (hi : ∀ r, iIndepFun (counts r) P)
    (he : ∀ r, ℱ r = MeasurableSpace.comap (countVec (counts r)) inferInstance)
    (hgen : Measurable[⨆ r, ℱ r] V)
    (hs : ∀ r (k : Fin (dim r) → ℕ) (i : Fin (dim r)), Scheduled S start
      (condDistrib V (countVec (counts r)) P k) (condDistrib V (countVec (counts r)) P (k + Pi.single i 1))) :
    (∫ ω, test l x (V ω) ∂P) * (∫ ω, test l y (V ω) ∂P) ≤
      ∫ ω, test l x (V ω) * test l y (V ω) ∂P := by
  let A (z : State d) (r : ℕ) (ω : Ω) :=
    avgTest P (counts r) V l z (countVec (counts r) ω)
  have ma (z : State d) (r : ℕ) : Measurable (A z r) :=
    (measurable_of_countable (avgTest P (counts r) V l z)).comp
      (measurable_pi_iff.mpr (hc r) : Measurable (countVec (counts r)))
  have proj (z : State d) (r : ℕ) :
      P[fun ω => test l z (V ω) | ℱ r] =ᵐ[P] A z r := by
    rw [he r]
    exact projection hV hl z (hc r)
  have conv (z : State d) : ∀ᵐ ω ∂P, Tendsto (fun r => A z r ω) atTop (𝓝 (test l z (V ω))) := by
    have hz := (test_int P hV hl z).tendsto_ae_condExp (ℱ := ℱ)
      ((measurable_test l z).comp hgen).stronglyMeasurable
    filter_upwards [hz, ae_all_iff.mpr (proj z)] with ω hω h
    exact hω.congr h
  have lim : Tendsto (fun r => ∫ ω, A x r ω * A y r ω ∂P) atTop
      (𝓝 (∫ ω, test l x (V ω) * test l y (V ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun r => ((ma x r).mul (ma y r)).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro r
      refine ae_of_all _ fun ω => ?_
      rw [norm_mul]
      exact (mul_le_mul (avg_bound hl x _) (avg_bound hl y _) (norm_nonneg _) zero_le_one).trans (by simp)
    · filter_upwards [conv x, conv y] with ω hx hy using hx.mul hy
  apply ge_of_tendsto lim
  refine Eventually.of_forall fun r => ?_
  have anti (z : State d) : Antitone (avgTest P (counts r) V l z) :=
    antitone_of_increment fun k i => scheduled_test (hs r k i) hl z
  have eq (z : State d) : (∫ ω, A z r ω ∂P) = ∫ ω, test l z (V ω) ∂P :=
    (integral_congr_ae (proj z r).symm).trans (integral_condExp (ℱ.le r))
  rw [← eq x, ← eq y]
  exact independent_counts (hc r) (hi r) (anti x) (anti y) (avg_bound hl x) (avg_bound hl y)

#print axioms chain_of_schedules
end Unified.Theory14
