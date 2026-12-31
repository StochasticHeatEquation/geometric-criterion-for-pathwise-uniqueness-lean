import Unified.Laplace30.PartsBridge
open MeasureTheory Filter Set SheTheorem
open Unified.Theory12 Unified.Theory12.DC30
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.MarkedGrid
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    {S : Strip} {K T ξ γ : ℝ} {A : Set ℝ}
    {f g : ℝ≥0 → Ω → ℝ → ℝ} {u : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {μ : Measure ℝ} [IsFiniteMeasure μ] {n : ℕ} {η : ℝ}
    {X Y B G : ℝ × Ω × ℝ → ℝ} {hK : 0 < K}
    {J : ℝ → Ω → Prop}

/-- Both fields are set to zero after the same random time. The `Read`
uses the compensated integral under the original probability on every path.
The equation itself is only asserted while the time is still active. -/
def UntilRead (D : Stable.MarkedPRM a P F) (S : Strip) (hK : 0 < K)
    (j : Ω → Prop) (c : ℝ) (X : Ω → ℝ) (f : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  ∃ R : Ω → ℝ, Read D S hK R f ∧ ∀ᵐ ω ∂P,
    (j ω → X ω - c = R ω) ∧ (¬ j ω → X ω = 0)

theorem read_l2 {R : Ω → ℝ} (r : Read D S hK R f) : MemLp R 2 P := by
  obtain ⟨p,i,he⟩ := r
  exact (Lp.memLp _).ae_eq he.symm

theorem until_cost {c d : ℝ} {j : Ω → Prop} {x y : Ω → ℝ}
    (rx : UntilRead D S hK j c x f) (ry : UntilRead D S hK j d y g) :
    (∫ ω, (x ω - y ω)^2 ∂P) ≤ 2*(c-d)^2 +
      2 * variance a K S * ∫ z, (plain f z - plain g z)^2 ∂baseMeasure P := by
  obtain ⟨R,r,hr⟩ := rx
  obtain ⟨V,v,hv⟩ := ry
  refine le_trans ?_ (reads_bound (d:=c-d) r v)
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (((memLp_const (c-d)).add (read_l2 r)).sub (read_l2 v)).integrable_sq ?_
  filter_upwards [hr,hv] with ω hw hq
  by_cases hj : j ω
  · rw [← hw.1 hj,← hq.1 hj]
    exact le_of_eq (by ring)
  · rw [hw.2 hj,hq.2 hj,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact sq_nonneg _

def UntilGrid (D : Stable.MarkedPRM a P F) (S : Strip) (hK : 0 < K)
    (μ : Measure ℝ) (n : ℕ) (T : ℝ) (J : ℝ → Ω → Prop) (X G : ℝ × Ω × ℝ → ℝ) : Prop :=
  ∀ᵐ p ∂volume, p ∈ slab T →
    UntilRead D S hK (J p.1) (startValue n μ p.1 p.2) (row X p)
      (bindRow (gridImpulse n T) p G)

def UntilLine (D : Stable.MarkedPRM a P F) (S : Strip) (hK : 0 < K)
    (μ : Measure ℝ) (T : ℝ) (J : ℝ → Ω → Prop) (X B : ℝ × Ω × ℝ → ℝ) : Prop :=
  ∀ᵐ p ∂volume, p ∈ slab T →
    UntilRead D S hK (J p.1) (lineStart μ p) (row X p)
      (bindRow (freeImpulse T) p B)

end Unified.Laplace30.MarkedGrid
