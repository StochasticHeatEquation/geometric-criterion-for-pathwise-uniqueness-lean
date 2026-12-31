import Unified.Local17.HalfScale
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Transition between the nonzero state space of normalized-resolvent-bounds
and the full state space of ZoomTransition.unitQ (24c8b2aa). The restriction
is specified by an equality of measures. No eigenrelation at zero or on the
full space is assumed.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

noncomputable section
namespace Unified.Local17

variable {S : Type*} {z : S}

def restoreZero (z : S) (f : {x : S // x ≠ z} → ℝ) (x : S) : ℝ := by
  classical
  exact if hx : x ≠ z then f ⟨x, hx⟩ else 0

@[simp] theorem restoreZero_zero (f : {x : S // x ≠ z} → ℝ) : restoreZero z f z = 0 := by
  simp [restoreZero]

@[simp] theorem restoreZero_val (f : {x : S // x ≠ z} → ℝ) (x : {x : S // x ≠ z}) :
    restoreZero z f x.val = f x := by
  simp [restoreZero, x.property]

variable [MeasurableSpace S] [MeasurableSingletonClass S]

theorem restoreZero_measurable {f : {x : S // x ≠ z} → ℝ} (mf : Measurable f) :
    Measurable (restoreZero z f) := by
  apply measurable_of_measurable_on_compl_singleton z
  have e : {x | x ≠ z}.domRestrict (restoreZero z f) = f := funext (restoreZero_val f)
  rwa [e]

variable {P : Kernel {x : S // x ≠ z} {x : S // x ≠ z}}
    {K : ℝ≥0 → Kernel S S} {focus : ℝ → ℝ → ℝ → S → S} {k b r ρ : ℝ}

def KilledZoom (z : S) (K : ℝ≥0 → Kernel S S) (focus : ℝ → ℝ → ℝ → S → S)
    (k b : ℝ) (P : Kernel {x : S // x ≠ z} {x : S // x ≠ z}) : Prop :=
  ∀ x, (P x).map Subtype.val =
    ((K (1-b).toNNReal x.val).map (focus b k 0)).restrict {s | s ≠ z}

theorem killed_read {f : {x : S // x ≠ z} → ℝ}
    (mk : Measurable (focus b k 0)) (mf : Measurable f)
    (hk : KilledZoom z K focus k b P) (x : {x : S // x ≠ z}) :
    readQ K focus k b (restoreZero z f) x.val = act P f x := by
  have m := restoreZero_measurable mf
  have h : ∀ s, s ∉ {y | y ≠ z} → restoreZero z f s = 0 := by
    intro s hs
    have e : s = z := by simpa using hs
    rw [e, restoreZero_zero]
  have t : (∫ y, restoreZero z f y ∂(P x).map Subtype.val) = act P f x := by
    rw [integral_map measurable_subtypeVal.aemeasurable m.aestronglyMeasurable]
    simp only [restoreZero_val, act]
  rw [hk x, setIntegral_eq_integral_of_forall_compl_eq_zero h,
    integral_map mk.aemeasurable m.aestronglyMeasurable] at t
  exact t

theorem restored_eigen {f : {x : S // x ≠ z} → ℝ}
    (mk : Measurable (focus b k 0)) (mf : Measurable f)
    (hk : KilledZoom z K focus k b P)
    (hz : K (1-b).toNNReal z = Measure.dirac z) (fz : focus b k 0 z = z)
    (he : ∀ x, act P f x = r * f x) (x : S) :
    readQ K focus k b (restoreZero z f) x = r * restoreZero z f x := by
  by_cases hx : x = z
  · subst x
    rw [readQ, hz, integral_dirac, fz, restoreZero_zero, mul_zero]
  · let y : {x : S // x ≠ z} := ⟨x,hx⟩
    change readQ K focus k b (restoreZero z f) y.val = r * restoreZero z f y.val
    rw [killed_read mk mf hk, restoreZero_val, he]

theorem extracted_half_eigen {V J F : {x : S // x ≠ z} → ℝ}
    {l D : ℕ → ℝ} {h : ℕ → {x : S // x ≠ z} → ℝ}
    (hv : ∀ x, 0 < V x) (iv : ∀ x, Integrable V (P x))
    (mj : Measurable J) (hj : ∀ x, 0 ≤ J x)
    (hi : ∀ n x, Integrable ((act P)^[n] J) (P x))
    (hl : ∀ n, (1/2 : ℝ)^ρ < l n) (hd : ∀ n, 1 ≤ D n)
    (tl : Tendsto l atTop (𝓝 ((1/2 : ℝ)^ρ))) (td : Tendsto D atTop atTop)
    (hn : ∀ n, HasWeightedNorm V (h n) (D n))
    (hs : ∀ n, WeightedLimit V (sums P J (l n)) (h n))
    (t : WeightedLimit V (fun n => normalize (D n) (h n)) F)
    (mk : Measurable (focus (1/2) k 0)) (hk : KilledZoom z K focus k (1/2) P)
    (hz : K (1-1/2 : ℝ).toNNReal z = Measure.dirac z) (fz : focus (1/2) k 0 z = z) :
    Measurable (restoreZero z F) ∧ restoreZero z F z = 0 ∧ HasWeightedNorm V F 1 ∧
    (∀ x, 0 ≤ restoreZero z F x ∧ restoreZero z F x ≤ restoreZero z V x) ∧
    ∀ x, readQ K focus k (1/2) (restoreZero z F) x = (1/2 : ℝ)^ρ * restoreZero z F x := by
  obtain ⟨mf, unit, props⟩ :=
    extracted_resolvent_eigen hv iv mj hj hi (by positivity) hl hd tl td hn hs t
  refine ⟨restoreZero_measurable mf, restoreZero_zero F, unit, ?_,
    restored_eigen mk mf hk hz fz (fun x => (props x).2.2.2)⟩
  intro x
  by_cases hx : x = z
  · subst x; simp
  · simpa only [restoreZero, dite_eq_left hx] using
      And.intro (props ⟨x,hx⟩).1 (props ⟨x,hx⟩).2.1

end Unified.Local17
