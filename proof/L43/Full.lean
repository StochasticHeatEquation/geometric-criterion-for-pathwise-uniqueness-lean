import L43.Applied

/-! Remove the integer caps on the given physical noise. This is a
field assertion. The positivity of terminal measures is separate. -/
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

def Built (D : MarkedPRM a P F) (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    (A : Heat) (T : ℝ≥0) (c : ScalarField Ω) (G : Ω → ℝ × ℝ → ℝ)
    (H : ℕ → ScalarField Ω) : Prop :=
  (∀ i : ℕ, AllBands D A T U (i + 1 : ℝ) c (H i) G) ∧
  Full D A T U c (patch (capTime D hu hb) H) G ∧
  (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, ∀ i, (p.1 : WithTop ℝ≥0) ≤ capTime D hu hb i ω →
    patch (capTime D hu hb) H p.1 ω p.2 = H i p.1 ω p.2) ∧
  ∀ w, Full D A T U c w G → ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
    patch (capTime D hu hb) H p.1 ω p.2 = w p.1 ω p.2

include hc in
theorem build_full (h : ∀ i : ℕ, AllBands D A T U (i + 1 : ℝ) c (H i) G) :
    Built D hu hb A T c G H := by
  have hcap := fun i => (h i).1
  have hf := patch_full D hu hb A hc hcap
  exact ⟨h,hf,(cap_patch D hu hb A hc hcap).2,fun _ hw => full_unique D hu hb A hc hf hw⟩

include hc in
theorem built_of_budgets (R : Budgets F P T G) (hA : RestrictsHeat A) :
    ∃ H, Built D hu hb A T c G H := by
  obtain ⟨H,h⟩ := caps_without_moments D hu hb A hc R hA
  exact ⟨H,build_full D hu hb A hc h⟩

include hc in
theorem inserted_full (hξ : Measurable[F 0] ξ) (T : ℝ≥0) :
    ∃ H H', Built D hu hb (killed V) T c
        (beforeInput I (V.initial Wiener ξ) (V.impulse Wiener)) H ∧
      Built D hu hb freeHeat T c (beforeInput I (startFlow ξ) impulseFlow) H' := by
  obtain ⟨H,h⟩ := killed_insert_caps_without_moments D hu hb hc I V hξ T
  obtain ⟨H',h'⟩ := free_insert_caps_without_moments D hu hb hc I hξ T
  exact ⟨H,H',build_full D hu hb _ hc h,build_full D hu hb _ hc h'⟩

end Unified.Theory11.BandClosure

#print axioms Unified.Theory11.BandClosure.inserted_full
