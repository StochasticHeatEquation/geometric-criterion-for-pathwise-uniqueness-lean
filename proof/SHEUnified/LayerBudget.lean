import SHEUnified.SafeLimits
import SHEUnified.LayerPath
import SHEUnified.R3.PositiveMean
import Unified.Theory14.UsualSource
import Unified.Theory14.StoppedBridge

open MeasureTheory Set Unified.Theory14 Unified.Theory14.Dual
open scoped NNReal ENNReal

namespace SHEUnified

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {D : Finset ℤ} {L : Model D} {T : ℝ≥0}
    {N : ℤ → Ω → Measure Raw} {f : ℤ → ℝ}

/-- Restriction of the driving measure does not change any accepted atom
or the jump integral, even at the time of the first crossing. -/
theorem restrict_stopped_chain {R : ℝ} {τ : Ω → WithTop ℝ≥0} {X U : ℝ≥0 × Ω → ℤ → ℝ}
    (C : R3.StoppedChain L T P F N f R τ X U) :
    R3.StoppedChain L T P F (positive N) f R τ X U := by
  refine ⟨C.initial,C.above,C.stop,C.adapted,C.before,C.left,?_,?_,C.positive⟩
  · filter_upwards [C.changes] with ω h
    exact (show changes L N τ X U ω from h).positive_axis
  · filter_upwards [C.equation] with ω h
    intro i hi
    let q := Unified.Theory13.rate L.l L.α L.e (Unified.Theory13.live τ U)
    have he : Unified.Theory13.jump (positive N) q i ω = Unified.Theory13.jump N q i ω :=
      congrArg ENNReal.toReal (Source.same_jump N i ω (q i))
    rw [he]
    exact h i hi

variable [IsProbabilityMeasure P]

/-- The positive-axis condition used in the independently checked stopped
mean theorem on the same completed filtration as the actual dynamics. -/
theorem usual_positive_input [P.IsComplete] {Y : Ω → Source.Space D}
    (hy : MeasurePreserving Y P (Source.law D (fullIntensity L T))) :
    R3.PositiveCompensation L T P (Source.Lift.usual P (Source.Lift.recorded hy.measurable))
      (Source.Lift.driver Y) := by
  intro i hi g hg
  obtain ⟨hm,he⟩ := Source.Lift.positive_compensation hy i hi g hg
  refine ⟨hm.aemeasurable,he.trans ?_⟩
  exact (lintegral_congr (Source.Lift.nested hy (volume.restrict (Ioi (0 : ℝ))) g hg)).symm

/-- Package the per-level observable and exit estimates for the limit.
All expectations and all exit bounds are applications of R3. -/
theorem layer_budgets {R : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℝ≥0}
    {X U : ℕ → ℝ≥0 × Ω → ℤ → ℝ}
    (H : R3.PositiveCompensation L T P F N)
    (C : ∀ n, R3.StoppedChain L T P F N f (R n) (τ n) (X n) (U n))
    (hit : ∀ n ω, τ n ω ≤ (T : WithTop ℝ≥0) → R n ≤ mass L (X n (T,ω))) :
    let S := fun n ω => mass L (X n (T,ω))
    (∀ n, 0 < R n) ∧
    (∀ n, P.real {ω | τ n ω ≤ (T : WithTop ℝ≥0)} ≤ mass L f / R n) ∧
    (∀ n, Measurable (fun ω => pack D (X n (T,ω)))) ∧
    (∀ n, Measurable (S n)) ∧ (∀ n, 0 ≤ᵐ[P] S n) ∧
    ∀ n, Integrable (S n) P ∧ (∫ ω, S n ω ∂P) ≤ mass L f := by
  have h (n : ℕ) (i : ℤ) (hi : i ∈ D) : Measurable fun ω => X n (T,ω) i :=
    ((C n).adapted T i hi).mono (F.le T) le_rfl
  have cp (n) := restrict_stopped_chain (C n)
  refine ⟨fun n => lt_of_le_of_lt
    (mul_nonneg L.hl.le (Finset.sum_nonneg (C n).initial)) (C n).above,
    fun n => R3.dual_stopped_exit H (cp n) (hit n),?_,?_,?_,
    fun n => R3.dual_stopped_mean H (cp n)⟩
  · intro n
    exact measurable_pi_iff.mpr fun j =>
      (h n (coord j) (D.orderIsoOfFin rfl j).property).real_toNNReal
  · intro n
    exact measurable_const.mul (Finset.measurable_fun_sum D (h n))
  · intro n
    exact (C n).positive.mono fun _ h => mul_nonneg L.hl.le (Finset.sum_nonneg h)

/-- Couple all the safe terminal values and obtain the mass bound on the
same vector as the finite interlacing path. Neither consistency of a pair
of stopped chains nor nesting of the crossing events is assumed. -/
theorem layer_path_limit {R : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℝ≥0}
    {X U : ℕ → ℝ≥0 × Ω → ℤ → ℝ} (hT : 0 < T)
    (H : SitePRM P L T (positive N)) (hc : R3.PositiveCompensation L T P F N)
    (C : ∀ n, R3.StoppedChain L T P F N f (R n) (τ n) (X n) (U n))
    (hit : ∀ n ω, τ n ω ≤ (T : WithTop ℝ≥0) → R n ≤ mass L (X n (T,ω)))
    (high : ∀ b : ℝ, ∃ n, b < R n)
    (init : ∀ n, ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ n ω → ∀ i ∈ D, X n (0,ω) i = f i)
    (eqn : ∀ n, ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ n ω →
      Coordinates L T N (τ n) (X n) (U n) ω) :
    ∃ W : Ω → Vec D, Measurable W ∧
      (∀ᵐ ω ∂P, ∀ n, (T : WithTop ℝ≥0) < τ n ω → W ω = pack D (X n (T,ω))) ∧
      Integrable (fun ω => mass L (ext0 (W ω))) P ∧
      (∫ ω, mass L (ext0 (W ω)) ∂P) ≤ mass L f ∧
      ∀ᵐ ω ∂P, ∃ p : Unified.Theory14.Path (scheme L) (pack D f) (T : ℝ) time
        (flow L) (points D (positive N) ω), W ω = p.state T := by
  obtain ⟨pos,bound,my,mz,hp,hi⟩ := layer_budgets hc C hit
  let E (n : ℕ) := {ω | τ n ω ≤ (T : WithTop ℝ≥0)}
  have ok (n : ℕ) : ∀ᵐ ω ∂P, ω ∉ E n →
      mass L (ext0 (pack D (X n (T,ω)))) = mass L (X n (T,ω)) ∧
      ∃ p : Unified.Theory14.Path (scheme L) (pack D f) (T : ℝ) time (flow L)
        (points D (positive N) ω), pack D (X n (T,ω)) = p.state T := by
    filter_upwards [layer_terminal H (C n) (init n) (eqn n)] with ω h hn
    exact h (lt_of_not_ge hn)
  obtain ⟨W,mw,hw,hi',hb,paths⟩ := safe_path_limit (E := E) (S := scheme L)
    (f := pack D f) (flow := flow L) (Y := fun n ω => pack D (X n (T,ω)))
    (Z := fun n ω => mass L (X n (T,ω))) (fun v => mass L (ext0 v))
    (NNReal.coe_pos.mpr hT) H.time_simple pos high bound my mz hp hi ok
  refine ⟨W,mw,?_,hi',hb,paths⟩
  filter_upwards [hw] with ω h n hn
  exact h n (not_le.mpr hn)

end SHEUnified
