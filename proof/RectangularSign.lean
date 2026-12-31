import StablePass

/-! From a rectangle sign to the lattice law. The finite law is stated first
for arbitrary vectors of cell masses, independently of any continuum start.
Past denotes the completed driving input up to a time, not the entire future. -/
noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {t : ℝ}

abbrev RectNoise (n : ℕ) (Ω : Type*) := ℝ≥0 → ℝ≥0 → sites n → Ω → ℝ

structure Packet (Past : ℝ≥0 → MeasurableSpace Ω) (n : ℕ) (t : ℝ) where
  a : ℝ≥0
  b : ℝ≥0
  i : sites n
  lt : a < b
  stop : b ≤ t.toNNReal
  D : Ω → ℝ
  past : Measurable[Past a] D
  nn : ∀ ω, 0 ≤ D ω
  bd : ∃ C : ℝ, ∀ ω, D ω ≤ C

variable {Past : ℝ≥0 → MeasurableSpace Ω} {L : RectNoise n Ω}
    {X Y : Ω → sites n → ℝ}

def value (L : RectNoise n Ω) (q : Packet Past n t) (ω : Ω) :=
  q.D ω * L q.a q.b q.i ω

def RectSign (P : Measure Ω) (Past : ℝ≥0 → MeasurableSpace Ω) (t : ℝ)
    (L : RectNoise n Ω) (Y : Ω → sites n → ℝ) : Prop :=
  ∀ (q : Packet Past n t) (φ : (sites n → ℝ) → ℝ),
    Measurable φ → Antitone φ → (∀ x, 0 ≤ φ x) → (∃ C : ℝ, ∀ x, φ x ≤ C) →
    (∫ ω, value L q ω * φ (Y ω) ∂P) ≤ 0

def massPair (t : ℝ) (ν g : sites n → ℝ) := ∑ i, ν i * (semigroup n t *ᵥ g) i

/-- The backward integral of f_s e (b(X_-)-b(Y_-)) is the L1 limit
of finite sums of nonnegative bounded past weights times rectangle noise.
The approximation does not depend on the decreasing functional. -/
def RectApprox (P : Measure Ω) (Past : ℝ≥0 → MeasurableSpace Ω) (t : ℝ)
    (L : RectNoise n Ω) (ν : sites n → ℝ) (X Y : Ω → sites n → ℝ) : Prop :=
  ∀ g : sites n → ℝ, (∀ i, 0 ≤ g i) →
    Integrable (fun ω => meshDiff g (X ω) (Y ω)) P ∧
    ∃ (d : ℕ → ℕ) (q : ∀ k, Fin (d k) → Packet Past n t),
      (∀ k j, Integrable (value L (q k j)) P) ∧
      Tendsto (fun k => ∫ ω, ‖meshDiff g (X ω) (Y ω) - massPair t ν g -
        ∑ j, value L (q k j) ω‖ ∂P) atTop (𝓝 0)

theorem cell_mass_sign {ν : sites n → ℝ} (hm : Measurable Y)
    (hs : RectSign P Past t L Y) (ha : RectApprox P Past t L ν X Y)
    (g : sites n → ℝ) (hg : ∀ i, 0 ≤ g i)
    (φ : (sites n → ℝ) → ℝ) (hp : Measurable φ) (hd : Antitone φ)
    (hn : ∀ x, 0 ≤ φ x) (hb : ∃ C : ℝ, ∀ x, φ x ≤ C) :
    (∫ ω, meshDiff g (X ω) (Y ω) * φ (Y ω) ∂P) ≤
      massPair t ν g * ∫ ω, φ (Y ω) ∂P := by
  obtain ⟨hi,d,q,hq,hlim⟩ := ha g hg
  obtain ⟨C,hC⟩ := hb
  let c := massPair t ν g
  let Z := fun ω => meshDiff g (X ω) (Y ω)
  let F := fun ω => φ (Y ω)
  have hf : AEStronglyMeasurable F P := (hp.comp hm).aestronglyMeasurable
  have hbd (ω : Ω) : ‖F ω‖ ≤ C := by
    rw [Real.norm_of_nonneg (show 0 ≤ F ω from hn _)]
    exact hC _
  have hfi : Integrable F P := (integrable_const C).mono' hf (ae_of_all _ hbd)
  have hz : Integrable (fun ω => Z ω * F ω) P := hi.mul_bdd hf (ae_of_all _ hbd)
  have hc : Integrable (fun ω => c * F ω) P := hfi.const_mul c
  let S (k : ℕ) (ω : Ω) := ∑ j, value L (q k j) ω
  have hsi (k : ℕ) : Integrable (S k) P := integrable_finsetSum _ fun j _ => hq k j
  have htest (k : ℕ) : (∫ ω, S k ω * F ω ∂P) ≤ 0 := by
    simp only [S, Finset.sum_mul]
    rw [integral_finsetSum _ (fun j _ => (hq k j).mul_bdd hf (ae_of_all _ hbd))]
    exact Finset.sum_nonpos fun j _ => hs (q k j) φ hp hd hn ⟨C,hC⟩
  have hbound (k : ℕ) : (∫ ω, Z ω * F ω ∂P) - c * (∫ ω, F ω ∂P) ≤
      (∫ ω, ‖Z ω - c - S k ω‖ ∂P) * C := by
    have hsi' : Integrable (fun ω => S k ω * F ω) P :=
      (hsi k).mul_bdd hf (ae_of_all _ hbd)
    have hmid : (∫ ω, Z ω * F ω - c * F ω - S k ω * F ω ∂P) ≤
        ∫ ω, ‖Z ω - c - S k ω‖ * C ∂P := by
      refine integral_mono ((hz.sub hc).sub hsi')
        ((((hi.sub (integrable_const c)).sub (hsi k)).norm).mul_const C) ?_
      intro ω
      change Z ω * F ω - c * F ω - S k ω * F ω ≤ ‖Z ω - c - S k ω‖ * C
      rw [← sub_mul, ← sub_mul]
      exact (le_abs_self _).trans (by
        rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hbd ω) (norm_nonneg _))
    have hzm : Integrable (fun ω => Z ω * F ω - c * F ω) P := hz.sub hc
    rw [integral_sub hzm hsi', integral_sub hz hc, integral_const_mul,
      integral_mul_const] at hmid
    linarith only [htest k, hmid]
  have h := ge_of_tendsto (hlim.mul_const C) (Eventually.of_forall hbound)
  rw [zero_mul] at h
  exact sub_nonpos.mp h

theorem cell_law_of_rectangles {ν : Measure ℝ} (hm : Measurable Y)
    (hs : RectSign P Past t L Y)
    (ha : RectApprox P Past t L (fun i => ν.real (tile n i.val)) X Y) :
    CellSign P ν t X Y :=
  cell_mass_sign hm hs ha

theorem grid_integrable (hn : 0 < n) {ν : sites n → ℝ}
    (ho : ∀ᵐ ω ∂P, (∀ i, 0 ≤ Y ω i) ∧ Y ω ≤ X ω)
    (ha : RectApprox P Past t L ν X Y) (g : ℝ →ᵇ ℝ) (hg : ∀ x, 0 ≤ g x) :
    Integrable (fun ω => increment g (cellMeasure hn (X ω)) (cellMeasure hn (Y ω))) P := by
  have h := (ha (fun i => avg n g i.val)
    (fun i => div_nonneg (integral_nonneg hg) (by positivity))).1
  refine h.congr ?_
  filter_upwards [ho] with ω hw
  exact (difference_eq hn g (fun i => (hw.1 i).trans (hw.2 i)) hw.1).symm

theorem stable_from_rectangles {F : Filtration ℝ≥0 m} {a : Stable.Index}
    {D : Stable.MarkedPRM a P F} {S : Strip}
    {A B : Grids Ω} {U V : Ω → FiniteMeasure ℝ}
    (μ₀ ν : FiniteMeasure ℝ) (ht : 0 < t)
    (hx : ∀ k, Nonempty (CutRead D S (μ₀+ν : FiniteMeasure ℝ) t A U k))
    (hy : ∀ k, Nonempty (CutRead D S μ₀ t B V k))
    (hm : ∀ k, Measurable (B k))
    (ho : ∀ k, ∀ᵐ ω ∂P, (∀ i, 0 ≤ B k ω i) ∧ B k ω ≤ A k ω)
    (L : ∀ k, RectNoise (k+2) Ω)
    (hs : ∀ k, RectSign P Past t (L k) (B k))
    (ha : ∀ k, RectApprox P Past t (L k)
      (fun i => ν.toMeasure.real (tile (k+2) i.val)) (A k) (B k))
    (g : ℝ →ᵇ ℝ) (hg : ∀ x, 0 ≤ g x)
    (ψ : FiniteMeasure ℝ →ᵇ ℝ) (hp : ∀ x, 0 ≤ ψ x) (hd : Decreases ψ) :
    Integrable (fun ω => increment g (U ω) (V ω) * ψ (V ω)) P ∧
    (∫ ω, increment g (U ω) (V ω) * ψ (V ω) ∂P) ≤
      (∫ y, ∫ x, heatKernel t (x-y) * g x ∂volume ∂ν.toMeasure) * ∫ ω, ψ (V ω) ∂P :=
  stable_continuum μ₀ ν ht hx hy hm ho
    (fun k => cell_law_of_rectangles (hm k) (hs k) (ha k))
    g hg (fun k => grid_integrable (Nat.succ_pos (k+1)) (ho k) (ha k) g hg) ψ hp hd

end Unified.Theory12.DC30
end

#check Unified.Theory12.DC30.cell_mass_sign
#print axioms Unified.Theory12.DC30.cell_mass_sign
#check Unified.Theory12.DC30.cell_law_of_rectangles
#print axioms Unified.Theory12.DC30.cell_law_of_rectangles
#check Unified.Theory12.DC30.grid_integrable
#print axioms Unified.Theory12.DC30.grid_integrable
#check Unified.Theory12.DC30.stable_from_rectangles
#print axioms Unified.Theory12.DC30.stable_from_rectangles
