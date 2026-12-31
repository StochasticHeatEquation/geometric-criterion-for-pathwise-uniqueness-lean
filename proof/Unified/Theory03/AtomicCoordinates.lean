import Unified.Theory03.AtomicReadings

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Unified.Theory03.Forward

variable {ι : Type*} [Fintype ι] {x l u : ι → ℝ} {η : FiniteMeasure ℝ}
    {b k γ c C D R ρ : ℝ}

/-- Number the points and all their window pieces without padding. -/
def atomicEnumeration (l u : ι → ℝ) (b : ℝ) :
    AtomicIndex l u b ≃ Fin (Fintype.card (AtomicIndex l u b)) :=
  Fintype.equivFin _

/-- With no sites the index family is empty and the budget is zero. -/
theorem atomic_error_empty [IsEmpty ι] (v : AtomicIndex l u b → ℝ) :
    atomicError l u b k γ c C D v = 0 := by
  simp [atomicError]

/-- A single scalar comparison on Fin n can enforce the coordinate
tolerance as well as bound the actual sum. No test is truncated here. -/
theorem atomic_fin_budget {n : ℕ} (e : AtomicIndex l u b ≃ Fin n)
    (hg : γ < 1) {v : AtomicIndex l u b → ℝ}
    (hv : ∀ i, 0 < v (.inl i)) (hs : atomicError l u b k γ c C D v < 1/4) :
    ∃ err : (Fin n → ℝ) → ℝ, ContinuousAt err (v ∘ e.symm) ∧ err (v ∘ e.symm) < 1/4 ∧
      (∀ w, atomicError l u b k γ c C D (w ∘ e) ≤ err w) ∧
      ∀ w, err w < 1/2 →
        (∀ i, 0 < w (e (.inl i))) ∧ atomicError l u b k γ c C D (w ∘ e) < 1/2 := by
  obtain ⟨δ,hδ,ht⟩ := atomic_tolerance hg hv hs
  let f (w : Fin n → ℝ) := w ∘ e
  have hf : Continuous f := continuous_pi fun a => continuous_apply (e a)
  have he : f (v ∘ e.symm) = v := by ext a; simp [f]
  let err (w : Fin n → ℝ) :=
    max (atomicError l u b k γ c C D (f w)) (dist (f w) v / (2*δ))
  refine ⟨err,?_,?_,fun w => le_max_left _ _,?_⟩
  · exact (((continuous_atomicError hg).comp hf).max
      ((hf.dist continuous_const).div_const (2*δ))).continuousAt
  · unfold err
    rw [he, dist_self, zero_div]
    exact max_lt hs (by norm_num)
  intro w hw
  have hd : dist (f w) v / (2*δ) < 1/2 := (max_lt_iff.mp hw).2
  have hl : dist (f w) v < δ := by
    have := (div_lt_iff₀ (by positivity : 0 < 2*δ)).mp hd
    linarith
  apply ht (f w)
  simpa only [Real.dist_eq] using (dist_pi_lt_iff hδ).mp hl

#check atomicEnumeration
#print axioms atomicEnumeration
#check atomic_error_empty
#print axioms atomic_error_empty
#check atomic_fin_budget
#print axioms atomic_fin_budget
end Unified.Theory03.Forward
