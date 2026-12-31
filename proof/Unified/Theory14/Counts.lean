import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory
noncomputable section
namespace Unified.Theory14

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
  {f g : A → ℝ} {a b : ℝ}

theorem intB (μ : Measure A) [IsProbabilityMeasure μ] (h : ∀ x, ‖f x‖ ≤ a) :
    Integrable f μ :=
  Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable a (ae_of_all _ h)

omit [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] in
theorem mulB (hf : ∀ x, ‖f x‖ ≤ a) (hg : ∀ x, ‖g x‖ ≤ b) :
    ∀ x, ‖f x * g x‖ ≤ a * b := by
  intro x
  rw [norm_mul]
  exact mul_le_mul (hf x) (hg x) (norm_nonneg _) ((norm_nonneg _).trans (hf x))

theorem meanB (μ : Measure A) [IsProbabilityMeasure μ] (h : ∀ x, ‖f x‖ ≤ a) :
    ‖∫ x, f x ∂μ‖ ≤ a := by
  apply (norm_integral_le_integral_norm _).trans
  simpa using integral_mono (intB μ h).norm (integrable_const (μ := μ) a) h

/-- Integrate the two-copy inequality first in the second coordinate, then the first. -/
theorem scalar (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {u w : ℕ → ℝ} (hu : Antitone u) (hw : Antitone w)
    (bu : ∀ x, ‖u x‖ ≤ a) (bw : ∀ x, ‖w x‖ ≤ b) :
    (∫ x, u x ∂μ) * (∫ x, w x ∂μ) ≤ ∫ x, u x * w x ∂μ := by
  have iu := intB μ bu
  have iw := intB μ bw
  have ip := intB μ (mulB bu bw)
  have step (x : ℕ) : u x * (∫ y, w y ∂μ) + (∫ y, u y ∂μ) * w x ≤
      u x * w x + ∫ y, u y * w y ∂μ := by
    have h := integral_mono ((iw.const_mul (u x)).add (iu.mul_const (w x)))
      ((integrable_const (μ := μ) (u x * w x)).add ip) (by
        intro y
        change u x * w y + u y * w x ≤ u x * w x + u y * w y
        rcases le_total x y with h | h
        · nlinarith [mul_nonneg (sub_nonneg.mpr (hu h)) (sub_nonneg.mpr (hw h))]
        · nlinarith [mul_nonneg (sub_nonneg.mpr (hu h)) (sub_nonneg.mpr (hw h))])
    rw [integral_add' (iw.const_mul _) (iu.mul_const _),
        integral_add' (integrable_const _) ip, integral_const_mul, integral_mul_const] at h
    simpa using h
  have h := integral_mono ((iu.mul_const (∫ y, w y ∂μ)).add
    (iw.const_mul (∫ y, u y ∂μ))) (ip.add (integrable_const (∫ y, u y * w y ∂μ))) step
  rw [integral_add' (iu.mul_const _) (iw.const_mul _), integral_add' ip (integrable_const _),
    integral_mul_const, integral_const_mul, integral_const] at h
  simp only [probReal_univ, one_smul] at h
  linarith

/-- Adjoin one independent count to an associated count vector. -/
theorem adjoin [Preorder A] (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (ν : Measure A) [IsProbabilityMeasure ν]
    (ih : ∀ (u w : A → ℝ), Antitone u → Antitone w →
      (∀ x, ‖u x‖ ≤ a) → (∀ x, ‖w x‖ ≤ b) →
      (∫ x, u x ∂ν) * (∫ x, w x ∂ν) ≤ ∫ x, u x * w x ∂ν)
    (u w : ℕ × A → ℝ) (hu : Antitone u) (hw : Antitone w)
    (bu : ∀ x, ‖u x‖ ≤ a) (bw : ∀ x, ‖w x‖ ≤ b) :
    (∫ x, u x ∂μ.prod ν) * (∫ x, w x ∂μ.prod ν) ≤ ∫ x, u x * w x ∂μ.prod ν := by
  rw [integral_prod _ (intB _ bu), integral_prod _ (intB _ bw),
    integral_prod _ (intB _ (mulB bu bw))]
  have avg {v : ℕ × A → ℝ} {c : ℝ} (hv : Antitone v) (bv : ∀ x, ‖v x‖ ≤ c) :
      Antitone (fun i => ∫ x, v (i,x) ∂ν) := by
    intro i j hij
    exact integral_mono (intB ν (f := fun x => v (j,x)) fun x => bv (j,x)) (intB ν (f := fun x => v (i,x)) fun x => bv (i,x))
      (fun x => hv (show (i,x) ≤ (j,x) from ⟨hij,le_rfl⟩))
  have U (i : ℕ) := meanB ν (f := fun x => u (i,x)) (fun x => bu (i,x))
  have W (i : ℕ) := meanB ν (f := fun x => w (i,x)) (fun x => bw (i,x))
  apply (scalar μ (avg hu bu) (avg hw bw) U W).trans
  refine integral_mono (intB μ (mulB U W)) (intB μ (a := a*b) ?_) ?_
  · intro i
    exact meanB ν (f := fun x => u (i,x) * w (i,x)) (fun x => mulB bu bw (i,x))
  · intro i
    exact ih (fun x => u (i,x)) (fun x => w (i,x))
      (fun _ _ h => hu ⟨le_rfl,h⟩) (fun _ _ h => hw ⟨le_rfl,h⟩)
      (fun x => bu (i,x)) (fun x => bw (i,x))

open MeasureTheory.Measure

/-- Harris inequality on all of ℕⁿ, without truncating the count values. -/
theorem pi_counts {n : ℕ} (μ : Fin n → Measure ℕ) [∀ i, IsProbabilityMeasure (μ i)]
    (u w : (Fin n → ℕ) → ℝ) (hu : Antitone u) (hw : Antitone w)
    (bu : ∀ x, ‖u x‖ ≤ a) (bw : ∀ x, ‖w x‖ ≤ b) :
    (∫ x, u x ∂Measure.pi μ) * (∫ x, w x ∂Measure.pi μ) ≤
      ∫ x, u x * w x ∂Measure.pi μ := by
  induction n with
  | zero => simp [integral_unique]
  | succ n ih =>
    let i : Fin (n+1) := 0
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℕ) i).symm
    have he : Monotone e := by
      intro p q hp
      change i.insertNth (α := fun _ => ℕ) p.1 p.2 ≤ i.insertNth (α := fun _ => ℕ) q.1 q.2
      rw [Fin.insertNth_le_iff, Fin.insertNth_apply_same]
      exact ⟨hp.1, fun j => by simpa only [Fin.insertNth_apply_succAbove] using hp.2 j⟩
    have hm := (measurePreserving_piFinSuccAbove (α := fun _ => ℕ) μ i).symm
    rw [← hm.integral_comp' u, ← hm.integral_comp' w,
      ← hm.integral_comp' (fun x => u x * w x)]
    exact adjoin (μ i) (Measure.pi fun j => μ (i.succAbove j))
      (ih (fun j => μ (i.succAbove j))) (u ∘ e) (w ∘ e)
      (hu.comp_monotone he) (hw.comp_monotone he) (fun x => bu _) (fun x => bw _)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {C : Fin n → Ω → ℕ} {u w : (Fin n → ℕ) → ℝ}

theorem independent_counts (m : ∀ i, Measurable (C i)) (h : iIndepFun C P)
    (hu : Antitone u) (hw : Antitone w)
    (bu : ∀ x, ‖u x‖ ≤ a) (bw : ∀ x, ‖w x‖ ≤ b) :
    (∫ z, u (fun i => C i z) ∂P) * (∫ z, w (fun i => C i z) ∂P) ≤
      ∫ z, u (fun i => C i z) * w (fun i => C i z) ∂P := by
  have : ∀ i, IsProbabilityMeasure (P.map (C i)) :=
    fun i => (Measure.isProbabilityMeasure_map_iff (m i).aemeasurable).mpr inferInstance
  have eqn (v : (Fin n → ℕ) → ℝ) :
      (∫ z, v (fun i => C i z) ∂P) = ∫ x, v x ∂Measure.pi (fun i => P.map (C i)) := by
    rw [← h.map_fun_eq_pi_map (fun i => (m i).aemeasurable),
      integral_map (measurable_pi_iff.mpr m : Measurable (fun ω i => C i ω)).aemeasurable
        (measurable_of_countable v).aestronglyMeasurable]
  rw [eqn u, eqn w, eqn (fun x => u x * w x)]
  exact pi_counts _ u w hu hw bu bw

theorem opposite_counts (m : ∀ i, Measurable (C i)) (h : iIndepFun C P)
    (hu : Antitone u) (hw : Monotone w)
    (bu : ∀ x, ‖u x‖ ≤ a) (bw : ∀ x, ‖w x‖ ≤ b) :
    (∫ z, u (fun i => C i z) * w (fun i => C i z) ∂P) ≤
      (∫ z, u (fun i => C i z) ∂P) * (∫ z, w (fun i => C i z) ∂P) := by
  have hn : Antitone (fun x => -w x) := fun _ _ hxy => neg_le_neg (hw hxy)
  have := independent_counts m h hu hn bu (b := b) (fun x => by simpa using bw x)
  simpa only [mul_neg, integral_neg, neg_le_neg_iff] using this

#print axioms independent_counts
#print axioms opposite_counts
end Unified.Theory14
