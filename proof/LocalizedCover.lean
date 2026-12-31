import LocalizedHeat

open MeasureTheory Real Finset Metric
noncomputable section
namespace Localized

def piece (μ ν : FiniteMeasure ℝ) (s x r K : ℝ) :=
  if heat (μ : Measure ℝ) s x ≤ K then (ν : Measure ℝ).real (ball x r) else 0

lemma piece_nonneg (μ ν : FiniteMeasure ℝ) (s x r K : ℝ) : 0 ≤ piece μ ν s x r K := by
  unfold piece
  split
  · exact measureReal_nonneg
  · exact le_rfl

variable {ι : Type*}
theorem cover (μ ν : FiniteMeasure ℝ) {A D u k y M C R r : ℝ}
    (hu : 0 < u) (ha : 0 < A) (hd : 2*A ≤ D)
    (S : Finset ι) (x : ι → ℝ)
    (hxy : ∀ i ∈ S, (x i-y)^2 ≤ M*(D*u))
    (hc : ball y R ⊆ ⋃ i ∈ S, ball (x i) r) :
    piece μ ν (D*u) y R (C*(D*u)^k) ≤
      ∑ i ∈ S, piece μ ν (A*u) (x i) r ((√(D/A)*exp M*C*D^k)*u^k) := by
  by_cases h : heat (μ : Measure ℝ) (D*u) y ≤ C*(D*u)^k
  · unfold piece
    rw [ite_eq_left h]
    refine (measureReal_mono (μ:=(ν:Measure ℝ)) hc (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le S (fun i => ball (x i) r)).trans_eq ?_)
    exact sum_congr rfl (fun i hi => (ite_eq_left
      (transfer _ hu ha hd (hxy i hi) h)).symm)
  · rw [piece,ite_eq_right h]
    exact sum_nonneg (fun i _ => piece_nonneg ..)

theorem local_sum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (I : Finset ℕ) (S : ℕ → Finset ι) (x : ℕ → ι → ℝ)
    (μ ν : ℕ → Ω → FiniteMeasure ℝ) (u R r : ℕ → ℝ)
    {A D a k y M C b : ℝ} (ha : 0 < A) (hd : 2*A ≤ D)
    (hu : ∀ j ∈ I, 0 < u j)
    (hxy : ∀ j ∈ I, ∀ i ∈ S j, (x j i-y)^2 ≤ M*(D*u j))
    (hc : ∀ j ∈ I, ball y (R j) ⊆ ⋃ i ∈ S j, ball (x j i) (r j))
    (hi : ∀ j ∈ I, Integrable (fun z => piece (μ j z) (ν j z)
      (D*u j) y (R j) (C*(D*u j)^k)) P)
    (hj : ∀ j ∈ I, ∀ i ∈ S j, Integrable (fun z => piece (μ j z) (ν j z)
      (A*u j) (x j i) (r j) ((√(D/A)*exp M*C*D^k)*(u j)^k)) P)
    (hl : b ≤ ∑ j ∈ I, (D*u j)^(-a) * (∫ z, piece (μ j z) (ν j z)
      (D*u j) y (R j) (C*(D*u j)^k) ∂P)) :
    D^a * b ≤ ∑ j ∈ I, (u j)^(-a) * ∑ i ∈ S j, (∫ z,
      piece (μ j z) (ν j z) (A*u j) (x j i) (r j) ((√(D/A)*exp M*C*D^k)*(u j)^k) ∂P) := by
  have hp : 0 < D := by linarith
  refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ D^a)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro j h
  have he := hu j h
  rw [← mul_assoc,Real.mul_rpow hp.le he.le,← mul_assoc,← Real.rpow_add hp,
    add_neg_cancel,Real.rpow_zero,one_mul,← integral_finsetSum _ (hj j h)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact integral_mono (hi j h) (integrable_finsetSum _ (hj j h))
    (fun z => cover (μ j z) (ν j z) he ha hd (S j) (x j) (hxy j h) (hc j h))

#print axioms local_sum
end Localized
