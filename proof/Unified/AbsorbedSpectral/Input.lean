import Unified.AbsorbedSpectral.Gap

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal Unified.JointTransport.Rigidity
namespace Unified.AbsorbedSpectral
open JointTransport.Rigidity
open Theory06.Vague (Chart tests Code code density withinY)
open Local17 Local17.Physical
universe v

variable {Ω : ℕ → Type v} [m : ∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}

def vanishes (P : ∀ n, Measure (Ω n)) (E : ∀ n, Set (Ω n)) : Prop :=
  Tendsto (fun n => P n (E n)) atTop (𝓝 0)

theorem vanishes.union {E D : ∀ n, Set (Ω n)}
    (hE : vanishes P E) (hD : vanishes P D) : vanishes P (fun n => E n ∪ D n) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hE.add hD)
  · exact fun _ => zero_le
  · exact fun _ => measure_union_le _ _

theorem vanishes.finset {J : Type*} (s : Finset J) {E : J → ∀ n, Set (Ω n)}
    (hE : ∀ j ∈ s, vanishes P (E j)) :
    vanishes P (fun n => ⋃ j ∈ s, E j n) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_finsetSum s (fun j hj => hE j hj)))
  · exact fun _ => zero_le
  · exact fun _ => measure_biUnion_finset_le _ _

theorem vanishes.eventually_lt {E : ∀ n, Set (Ω n)} (h : vanishes P E)
    {τ : ℝ≥0∞} (hτ : 0 < τ) : ∀ᶠ n in atTop, P n (E n) < τ :=
  h.eventually (gt_mem_nhds hτ)

def testBad (γ : ℝ) (f : ℝ → ℝ) (x : ∀ n, Ω n → Slice)
    (Y : ∀ n, Ω n → FM) (side : Bool) (j : ↥tests × ℕ) (n : ℕ) : Set (Ω n) :=
  {a | 1/((j.2:ℝ)+1) <
    |code (Y n a : Measure ℝ) j.1 -
      transformedCode γ f (if side then (x n a).1.1 else (x n a).1.2) j.1|}

def weightBad (Y Z : ∀ n, Ω n → FM) (L : ℝ) (n : ℕ) : Set (Ω n) :=
  {a | L < moment (Y n a) 128 ∨ L < moment (Z n a) 128}

def errorBad (Φ : FM → ℝ) (Y Z : ∀ n, Ω n → FM) (c : ℕ → ℝ) (e : ℝ) (n : ℕ) : Set (Ω n) :=
  {a | e < |Φ (Y n a) - c n * Φ (Z n a)|}

variable {Q : ℕ → ProbabilityMeasure Slice} {R : ProbabilityMeasure Slice}
variable {x : ∀ n, Ω n → Slice} {Y Z : ∀ n, Ω n → FM}
variable {Φ : FM → ℝ} {γ c : ℝ} {b : ℕ → ℝ} {f : ℝ → ℝ}

/-- Consequences of the original common-short-absorption likelihood:
the unchanged cut law, actual terminal state tests and tight Y's.
The terminal comparison is on the same original probability spaces. -/
structure ShortLimitData (P : ∀ n, Measure (Ω n)) (Q : ℕ → ProbabilityMeasure Slice)
    (x : ∀ n, Ω n → Slice) (Y Z : ∀ n, Ω n → FM)
    (Φ : FM → ℝ) (γ : ℝ) (f : ℝ → ℝ) (b : ℕ → ℝ) : Prop where
  meas : ∀ n, Measurable (x n)
  law : ∀ n, (P n).map (x n) = (Q n : Measure Slice)
  levels : ∀ n, ∀ᵐ a ∂P n, x n a ∈ JointTransport.Rigidity.levels
  left : ∀ j, vanishes P (testBad γ f x Y true j)
  right : ∀ j, vanishes P (testBad γ f x Z false j)
  tight : ∀ τ : ℝ≥0∞, 0 < τ → ∃ L : ℝ, ∀ᶠ n in atTop, P n (weightBad Y Z L n) ≤ τ
  spectral : ∀ e : ℝ, 0 < e → vanishes P (errorBad Φ Y Z b e)

theorem weightBad_mono {L L' : ℝ} (h : L ≤ L') (n : ℕ) :
    weightBad Y Z L' n ⊆ weightBad Y Z L n := by
  intro a ha
  exact ha.imp (h.trans_lt) (h.trans_lt)

end Unified.AbsorbedSpectral
#print axioms Unified.AbsorbedSpectral.vanishes.finset
