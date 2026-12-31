import Actual.OrderedData
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight.Series
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace Driven
variable {I : Type} [Countable I]
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
  [∀ n, IsProbabilityMeasure (Pn n)] {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
  [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
  (D : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (M : I → FiniteMeasure ℝ) {j : ℕ → ℕ}
  (hp : ∀ n, 0 < j n) (hj : Tendsto j atTop atTop)
  (Z : I → Ω → Space) (hf : ∀ i t, seen (Z i) t ≤ F t)

include hf hj in
theorem ordered_white (W : WhiteNoise P F) (b : Scheme 2)
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (law : TendstoInDistribution
      (fun n => pack (D n) (atomic δ (hp n)) M b (hp n) (white_range hg hg'))
      atTop (fun ω => (fun i => Z i ω,white W ω)) Pn P) :
    ∃ X : I → Paths.Process Ω,
      (∀ i, path (display (Z i)) = Z i ∧ WhitePath W b γ (M i) (X i) (display (Z i))) ∧
      ∀ᵐ ω ∂P, OrderedPaths M X ω := by
  have hx (i : I) : ∃ X : Paths.Process Ω,
      path (display (Z i)) = Z i ∧ WhitePath W b γ (M i) X (display (Z i)) := by
    have hl : TendstoInDistribution
        (fun n => pairAt (D n) (atomic δ (hp n)) (M i) b (hp n) (white_range hg hg'))
        atTop (fun ω => (Z i ω,white W ω)) Pn P := law.continuous_comp (coord_cont i)
    obtain ⟨hv,hloc,he⟩ := display_input (hf i) hl
    obtain ⟨B,hB⟩ := gaussian_from_joint W D (M i) hp hj b hg hg' hv hloc (by rw [he]; exact hl)
    obtain ⟨X,hX,_,eq⟩ := gaussian_recovery hg hg' hv hloc B hB.1
    exact ⟨X,he,⟨hg,hg'⟩,hX,eq⟩
  choose X hX using hx
  exact ⟨X,hX,simultaneously M Z (fun i => (hX i).2.data)
    (series_order D (fun n => atomic δ (hp n)) M b hp (white_range hg hg') law)⟩

include hf hj in
theorem ordered_marked (B : MarkedPRM δ P F) (b : Scheme δ.val)
    (hg : 1/δ.val ≤ γ) (hg' : γ < 1)
    (law : TendstoInDistribution
      (fun n => pack (D n) (truncated δ (hp n)) M b (hp n) (stable_range δ hg hg'))
      atTop (fun ω => (fun i => Z i ω,stable B ω)) Pn P) :
    ∃ X : I → Paths.Process Ω,
      (∀ i, path (display (Z i)) = Z i ∧ MarkedPath B b γ (M i) (X i) (display (Z i))) ∧
      ∀ᵐ ω ∂P, OrderedPaths M X ω := by
  have hx (i : I) : ∃ X : Paths.Process Ω,
      path (display (Z i)) = Z i ∧ MarkedPath B b γ (M i) X (display (Z i)) := by
    have hl : TendstoInDistribution
        (fun n => pairAt (D n) (truncated δ (hp n)) (M i) b (hp n) (stable_range δ hg hg'))
        atTop (fun ω => (Z i ω,stable B ω)) Pn P := law.continuous_comp (coord_cont i)
    obtain ⟨hv,hloc,he⟩ := display_input (hf i) hl
    obtain ⟨H,hi,hr⟩ := stable_from_joint B D (M i) hp hj b hg hg' hv hloc (by rw [he]; exact hl)
    obtain ⟨X,hX,_,eq⟩ := stable_recovery hg hg' hv hloc hi hr.1
    exact ⟨X,he,⟨hg,hg'⟩,hX,eq⟩
  choose X hX using hx
  exact ⟨X,hX,simultaneously M Z (fun i => (hX i).2.data)
    (series_order D (fun n => truncated δ (hp n)) M b hp (stable_range δ hg hg') law)⟩

end SHEClosed.Actual.Tight.Series
