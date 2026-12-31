import L43.Pair
import SHEUnified.R2.LargerInserts
import SHEUnified.R2.StablePostInsert

/-! Reduction for the larger whole-line data. Only positivity of an
individual whole-line finite band is required in the residual branch. -/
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

def FreePrior (D : MarkedPRM a P F) (T : ℝ≥0) (U : Set ℝ)
    (d : ScalarField Ω) (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) : Prop :=
  ∀ (i k j : ℕ) (b : ScalarField Ω),
    Solves D freeHeat T U (lower j) (i+1 : ℝ) d b
      (beforeInput (I.limit k) (startFlow ξ) impulseFlow) →
    (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ b p.1 ω p.2) ∧
    ∀ S ≤ T, ∀ r ∈ ringSets, ∀ᵐ ω ∂P,
      0 ≤ rawRead D S U (lower j) (i+1 : ℝ) (heatTest S (oneSet r)) d b
        (priorStart S (heatTest S) ξ (I.limit k) (oneSet r)) ω

include hu hb hc in
theorem free_release (hξ : Measurable[F 0] ξ) (i : ℕ)
    (h : AllBands D freeHeat T U (i+1 : ℝ) c v (beforeInput I (startFlow ξ) impulseFlow))
    (ho : FreePrior D T U c ξ I) :
    (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ v p.1 ω p.2 ∧ v p.1 ω p.2 ≤ v p.1 ω p.2) ∧
    ∀ S ≤ T, ∃ f : ℕ → ScalarField Ω, FieldLimit F P T f v ∧
      RawPositive D S U lower (i+1 : ℝ) c f (heatTest S) (insertStart S (heatTest S) ξ I) := by
  obtain ⟨g,b,hg⟩ := free_insert_layer_limit D hu hb (by positivity : 0 < (i+1:ℝ)) hc I
    hξ lower_pos (fun j => (lower_lt i j).le) lower_zero h
  have hr := fun k j => ho i k j (b k j) (hg.2.2.1 k j)
  have mt := hg.2.2.2.2
  refine ⟨matched_band_order hg.2.1 hg.2.1 (mt T le_rfl) (mt T le_rfl) ?_,?_⟩
  · exact Eventually.of_forall fun j k =>
      (hr k j).1.mono fun _ hw => hw.mono fun _ h => ⟨h,le_rfl⟩
  intro S hS
  refine ⟨g,hg.2.1,?_⟩
  intro r hr' j hj
  have ht := one_test (ring_meas hr')
  filter_upwards [ae_all_iff.mpr (fun k => (hr k j).2 S hS r hr'),
    ae_all_iff.mpr (matched_read D hu hb hc hS hg.2.1 (mt S hS) (lower_pos j) hj
      (regular_heat S) ht ξ)] with ω hw he
  obtain ⟨k,hk⟩ := (I.eventually_same ω).exists
  have hlt : (S : WithTop ℝ≥0) < I.hit k ω := by rw [hk.2]; exact WithTop.coe_lt_top _
  rw [← he k hlt,raw_insert D (lower j) (i+1:ℝ) (heatTest S) ξ (I.limit k) (oneSet r) ω
    (fun _ _ => massRead_now _ _ _)]
  refine add_nonneg (hw k) (Finset.sum_nonneg ?_)
  intro l _
  split
  · apply integral_nonneg
    intro x
    by_cases h : x ∈ r <;> simp [oneSet,h]
  exact le_rfl

include hu hb in
theorem free_evolution_of_prior (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (hξ : Measurable[F 0] ξ)
    (ho : ∀ d, Multiplier F U d L → (∀ s ω y, 0 ≤ d s ω y) →
      SameCoefficient P T U c U d → FreePrior D T U d ξ I) :
    ∃ u Y, StableEvolution D none T c u ξ (.inserted .empty I) Y := by
  obtain ⟨d,hd,hn,he,_⟩ := nonnegative_driver_version D hu pc hL hbound
  obtain ⟨H,h⟩ := free_insert_caps_without_moments D hu hb hd I hξ T
  have hp := fun i => free_release D hu hb hd I hξ i (h i) (ho d hd hn he)
  have hs (S : ℝ≥0) (hS : S ≤ T) : ∃ N : ℕ → Ω → FiniteMeasure ℝ,
      CapFormulas D S U d H N (heatTest S) (insertStart S (heatTest S) ξ I) := by
    have hpos : PositiveBands D T S U d H (insertStart S (heatTest S) ξ I) := by
      intro i
      obtain ⟨g,hg,hg'⟩ := (hp i).2 S hS
      exact ⟨lower,g,lower_pos,lower_zero,hg,hg'⟩
    obtain ⟨N,_,hN⟩ := free_caps D hu hb hd hS (known_insert (regular_heat S) I S hξ) hpos
    exact ⟨N,hN⟩
  obtain ⟨u,_,Y,_,hy,_⟩ := stable_pair_of_version D hu hb none pc hL hbound hd.pred he
    hξ hξ (.inserted .empty I) (.inserted .empty I) (H := H) (K := H)
    (fun i => (h i).1) (fun i => (h i).1) (fun i => (hp i).1) (by
      intro S hS
      obtain ⟨N,hN⟩ := hs S hS
      exact ⟨N,N,hN,hN,fun _ => ae_of_all _ fun _ => le_rfl⟩)
  exact ⟨u,Y,hy⟩

end Unified.Theory11.BandClosure

#print axioms Unified.Theory11.BandClosure.free_evolution_of_prior
