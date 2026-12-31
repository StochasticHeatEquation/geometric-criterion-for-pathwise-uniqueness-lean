import Unified.Theory03.AtomicContinuity

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Unified.Theory03.Forward

variable {ι : Type*} [Fintype ι] {x l u : ι → ℝ} {η : FiniteMeasure ℝ}
    {b k γ c C D R ρ : ℝ}

/-- Only a change of finite coordinates. A normalized window reading
already contains the survival power of b, while the point reading is
unchanged. This lemma does not require a choice of zoom transform. -/
theorem atomic_weighted_budget {n : ℕ} (e : AtomicIndex l u b ≃ Fin n)
    (hb : 0 < b) (hg : γ < 1) {v : AtomicIndex l u b → ℝ}
    (hv : ∀ i, 0 < v (.inl i)) (hs : atomicError l u b k γ c C D v < 1/4)
    (t : Fin n → ℝ) (ht : ∀ i, t (e (.inl i)) = v (.inl i))
    (hw : ∀ i j, t (e (.inr ⟨i,j⟩)) = b^(-k-1/2) * v (.inr ⟨i,j⟩)) :
    ∃ err : (Fin n → ℝ) → ℝ, ContinuousAt err t ∧ err t < 1/4 ∧
      ∀ w, err w < 1/2 → (∀ i, 0 < w (e (.inl i))) ∧
        ∑ i, (C * Real.exp (-c * w (e (.inl i)) ^ (1-γ)) +
          ∑ j : Fin (gapCount (l i) (u i) b), D * w (e (.inr ⟨i,j⟩))) < 1/2 := by
  obtain ⟨err,hc,he,_,hgood⟩ := atomic_fin_budget e hg hv hs
  let s : AtomicIndex l u b → ℝ := Sum.elim (fun _ => 1) (fun _ => b^(-k-1/2))
  let f (w : Fin n → ℝ) (a : Fin n) := w a / s (e.symm a)
  have hf : Continuous f := continuous_pi fun a => (continuous_apply a).div_const _
  have hp : b^(-k-1/2) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have eq : f t = v ∘ e.symm := by
    ext a
    obtain ⟨i,rfl⟩ := e.surjective a
    cases i with
    | inl i => simp [f,s,ht]
    | inr ij =>
      rcases ij with ⟨i,j⟩
      simp only [f,s,e.symm_apply_apply,Sum.elim_inr,hw,Function.comp_apply]
      exact (div_eq_iff hp).mpr (mul_comm _ _)
  refine ⟨err ∘ f, ?_, ?_, ?_⟩
  · exact ContinuousAt.comp (f := f) (g := err) (by rw [eq]; exact hc) hf.continuousAt
  · change err (f t) < 1/4
    rwa [eq]
  intro w h
  obtain ⟨h1,h2⟩ := hgood (f w) h
  refine ⟨by simpa [f,s] using h1, ?_⟩
  simpa only [atomicError,Function.comp_apply,f,e.symm_apply_apply,s,Sum.elim_inl,
    Sum.elim_inr,div_one,mul_assoc,mul_div_cancel₀ _ hp] using h2

#check atomic_weighted_budget
#print axioms atomic_weighted_budget
end Unified.Theory03.Forward
