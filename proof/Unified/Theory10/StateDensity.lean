import Unified.Theory10.StateProcess

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)
open SheTheorem Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv
variable {u v c : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}
variable {L : ℝ} (A : Heat) (hc : Multiplier F U c L) [F.IsComplete P] [F.IsRightContinuous]
    {G : Ω → ℝ × ℝ → ℝ}
variable {φ : ℝ → ℝ} {B : ℝ} {f : ℝ≥0 × ℝ → ℝ}
open Unified.Gaussian
open scoped BoundedContinuousFunction
variable {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {X : ℕ → Ω → FiniteMeasure ℝ} {Y : Ω → FiniteMeasure ℝ}
    {K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ} {Z : (ℝ → ℝ) → Ω → ℝ}
variable {ξ : Ω → FiniteMeasure ℝ} {q : Ω × ℝ≥0 × ℝ → ℝ}

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem positive_patch (h : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
    (p.1 : WithTop ℝ≥0) ≤ capTime D hu hb i ω → 0 ≤ H i p.1 ω p.2) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ patch (capTime D hu hb) H p.1 ω p.2 := by
  have ha := stopped_order (T := T) (H := H) (H' := H) (P := P) (capTime D hu hb)
    fun i => (h i).mono fun _ hw => hw.mono fun _ hp ht => ⟨hp ht,le_rfl⟩
  exact ha.mono fun _ hw => hw.mono fun _ hp => hp.1

include hc in
theorem density_formula (hS : S ≤ T) (hξ : Measurable[F 0] ξ) (hq : Density F P T q)
    (h : ∀ i : ℕ, Capped D freeHeat T U (i+1 : ℝ) c (H i) (startFlow ξ + sourceFlow q))
    (hx : CapFormulas D S U c H X (backwardTest S) (densityStart S (heatTest S) ξ q))
    (hφ : Measurable φ) (hB : ∀ x, ‖φ x‖ ≤ B) :
    ∃ J, FullPair D S U (backwardTest S φ) c (patch (capTime D hu hb) H)
      (startRead ξ (heatTest S φ) + fun ω => ∫ x, sourceFlow q ω (S,x) * φ x)
      J (evaluate (stateAt (capTime D hu hb) S X) φ) := by
  obtain ⟨J,hJ,he⟩ := (original_noise D hu hb hc h
    (fun _ hf _ hb' => density_pairings D hu hb hc hS hξ hq hf hb' h) hx).2 φ hφ B hB
  refine ⟨J,hJ,?_⟩
  filter_upwards [density_duality hS hq hφ hB,he] with ω hw e
  simp only [Pi.add_apply] at e ⊢
  rw [e,hw.2]

namespace Window
variable (V : Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)

include hc in
theorem density_formula (hS : S ≤ T) (hξ : Measurable[F 0] ξ) (hq : Density F P T q)
    (h : ∀ i : ℕ, Capped D (V.pathDensity W bm).heat T U (i+1 : ℝ) c (H i)
      (V.initial W ξ + V.source W q))
    (hx : CapFormulas D S U c H X (V.test W S) (densityStart S (V.test W S) ξ q))
    (hφ : Measurable φ) (hB : ∀ x, ‖φ x‖ ≤ B) :
    ∃ J, FullPair D S U (V.test W S φ) c (patch (capTime D hu hb) H)
      (startRead ξ (V.test W S φ) + fun ω => ∫ x, V.source W q ω (S,x) * φ x)
      J (evaluate (stateAt (capTime D hu hb) S X) φ) := by
  have ha := V.density_state D hu hb hc W bm hS hξ hq h hx
  obtain ⟨J,hJ,he⟩ := ha.2.2.1.2.2.2.2.2.1 φ hφ B hB
  refine ⟨J,hJ,?_⟩
  filter_upwards [V.source_duality W bm hS hq hφ hB,he] with ω hw e
  simp only [densityStart,Pi.add_apply] at e ⊢
  rw [e,hw.2]

end Window
end Unified.Theory10
