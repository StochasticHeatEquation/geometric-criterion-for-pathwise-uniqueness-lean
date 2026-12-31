import L43.Matched
import SHEUnified.R2.StableMatchedPair

/-! Interface to the original matched-pair theorem. This section deliberately
exposes the still separate finite-band order problem. In particular no
hypothesis here supplies a cap, limit, matched family, terminal measure,
or order for a released input. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M : ℝ} (hm : 0 < M) {ε : ℕ → ℝ}
    {u v c : ℝ≥0 → Ω → ℝ → ℝ} {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (A : Heat) (hc : Multiplier F U c L)
    {G : Ω → ℝ × ℝ → ℝ}
open SHEUnified.R2 Unified.Theory07.Killing

variable {n : ℕ} (I : Inserts F n) {ξ : Ω → FiniteMeasure ℝ}
    (K : ℝ × ℝ → ℝ → ℝ) (hk : Measurable (Function.uncurry K))
    (ha : ∀ T s y, ⇑(A.atom T s y) =ᵐ[volume] Theory10.Window.slab K T (s,y))
    (V : Theory10.Window)
variable [F.IsComplete P] [F.IsRightContinuous]

def lower (j : ℕ) := (1 / ((j:ℝ) + 1)) / 2

theorem lower_pos (j : ℕ) : 0 < lower j := by unfold lower; positivity

theorem lower_lt (i j : ℕ) : lower j < (i+1 : ℝ) := by
  have h : (1:ℝ) / (j+1) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (j:ℝ)+1)).mpr
    simp
  unfold lower
  linarith [Nat.cast_nonneg (α := ℝ) i]

theorem lower_zero : Tendsto lower atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
  rw [zero_div] at h
  exact h

/-- A single finite band with the original, uncut initial measure and
one budget on the insertion table. Readings are taken *before* adding
any insertions at the endpoint, but *after* the noise there. -/
def PriorComparison (D : MarkedPRM a P F) (V : Theory10.Window) (T : ℝ≥0) (U : Set ℝ)
    (d : ScalarField Ω) (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) : Prop :=
  ∀ (i k j : ℕ) (b e : ScalarField Ω),
    Solves D (killed V) T U (lower j) (i+1 : ℝ) d b
      (beforeInput (I.limit k) (V.initial Wiener ξ) (V.impulse Wiener)) →
    Solves D freeHeat T U (lower j) (i+1 : ℝ) d e
      (beforeInput (I.limit k) (startFlow ξ) impulseFlow) →
    (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ b p.1 ω p.2 ∧ b p.1 ω p.2 ≤ e p.1 ω p.2) ∧
    ∀ S ≤ T, ∀ r ∈ ringSets, ∀ᵐ ω ∂P,
      0 ≤ rawRead D S U (lower j) (i+1 : ℝ) (V.test Wiener S (oneSet r)) d b
        (priorStart S (V.test Wiener S) ξ (I.limit k) (oneSet r)) ω ∧
      rawRead D S U (lower j) (i+1 : ℝ) (V.test Wiener S (oneSet r)) d b
        (priorStart S (V.test Wiener S) ξ (I.limit k) (oneSet r)) ω ≤
        rawRead D S U (lower j) (i+1 : ℝ) (heatTest S (oneSet r)) d e
          (priorStart S (heatTest S) ξ (I.limit k) (oneSet r)) ω

include hu hb in
theorem inserted_pair_of_prior (O : ℝ × ℝ)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (hξ : Measurable[F 0] ξ)
    (hsupp : ∀ᵐ ω ∂P, ∀ i, I.time i ω ≤ (T : WithTop ℝ≥0) →
      ∀ᵐ x ∂(I.mass i ω).toMeasure, x ∈ (openInterval O).V)
    (ho : ∀ d, Multiplier F U d L → (∀ s ω y, 0 ≤ d s ω y) →
      SameCoefficient P T U c U d → PriorComparison D (openInterval O) T U d ξ I) :
    ∃ w u W X, StableEvolution D (some O) T c w ξ (.inserted .empty I) W ∧
      StableEvolution D none T c u ξ (.inserted .empty I) X ∧
      ∀ s ≤ T, Ordered P T (W s) (X s) w u := by
  obtain ⟨d,hd,hn,he,_⟩ := nonnegative_driver_version D hu pc hL hbound
  obtain ⟨H,H',h,k⟩ := inserted_full D hu hb hd I (openInterval O) hξ T
  refine stable_pair_from_matched D hu hb O pc hL hbound hd he hξ hsupp
    (H := H) (K := H') (fun i => (h.1 i).1) (fun i => (k.1 i).1) ?_
  intro i
  have hm : 0 < (i+1 : ℝ) := by positivity
  have hle := fun j => (lower_lt i j).le
  obtain ⟨g,b,hg⟩ := killed_insert_layer_limit D hu hb hm hd I (openInterval O) hξ
    lower_pos hle lower_zero (h.1 i)
  obtain ⟨f,e,hf⟩ := free_insert_layer_limit D hu hb hm hd I hξ
    lower_pos hle lower_zero (k.1 i)
  have hr := fun l j => ho d hd hn he i l j (b l j) (e l j) (hg.2.2.1 l j) (hf.2.2.1 l j)
  exact ⟨lower,g,f,b,e,lower_pos,lower_zero,hg.2.1,hf.2.1,
    fun s hs => ⟨hg.2.2.2.2 s hs,hf.2.2.2.2 s hs⟩,
    fun l j => (hr l j).1,fun s hs l r hr' j _ => (hr l j).2 s hs r hr'⟩

end Unified.Theory11.BandClosure

#print axioms Unified.Theory11.BandClosure.inserted_pair_of_prior
