import Unified.Theory10.StateTransfer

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

def stateProcess (σ : ℕ → Ω → WithTop ℝ≥0) (T : ℝ≥0)
    (X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ) (s : ℝ≥0) :=
  stateAt σ (min s T) (X (min s T))

omit [F.IsComplete P] [F.IsRightContinuous] in
/-- Freeze after T. The a.e. identities in the conclusion are inside the
deterministic-time quantifier. No modification at random times is needed. -/
theorem adapted_patch
    {Xs : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ}
    {Ks : ℝ≥0 → (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ} {Zs : ℝ≥0 → (ℝ → ℝ) → Ω → ℝ}
    (h : ∀ s ≤ T, Realized D hu hb A T s c H (Xs s) G (Ks s) (Zs s)) :
    let σ := capTime D hu hb
    let Y := stateProcess σ T Xs
    Adapted F Y ∧ Full D A T U c (patch σ H) G ∧
    ∀ s ≤ T, Y s = stateAt σ s (Xs s) ∧
      (∀ᵐ ω ∂P, ∀ i, (s : WithTop ℝ≥0) < σ i ω → Y s ω = Xs s i ω) ∧
      FullFormulas D s U c (patch σ H) (Y s) (Ks s) (Zs s) ∧
      ∀ w Y', Full D A T U c w G → FullFormulas D s U c w Y' (Ks s) (Zs s) →
        Y s =ᵐ[P] Y' := by
  intro σ Y
  refine ⟨fun s => ?_, (h T le_rfl).1, ?_⟩
  · exact (h (min s T) (min_le_right _ _)).2.2.1.2.1.mono (F.mono (min_le_left _ _)) le_rfl
  intro s hs
  have ha := (h s hs).2.2.1
  have he : Y s = stateAt σ s (Xs s) := by simp only [Y,stateProcess,min_eq_left hs]
  rw [he]
  exact ⟨rfl,ha.2.2.1,ha.2.2.2.2.2.1,ha.2.2.2.2.2.2⟩

include hc in
/-- Only the integrand changes at the terminal fibre. The common input
Z, in particular its possible atom at S, is kept exactly as given. -/
theorem original_noise (h : ∀ i : ℕ, Capped D freeHeat T U (i+1 : ℝ) c (H i) G)
    (hr : AllReadings D hu hb freeHeat T S c H G (heatTest S) Z)
    (hx : CapFormulas D S U c H X (backwardTest S) Z) :
    Realized D hu hb freeHeat T S c H X G (heatTest S) Z ∧
    FullFormulas D S U c (patch (capTime D hu hb) H)
      (stateAt (capTime D hu hb) S X) (backwardTest S) Z := by
  have hp : CapFormulas D S U c H X (heatTest S) Z := by
    intro φ hφ B hB i
    obtain ⟨I,hI⟩ := hx φ hφ B hB i
    exact ⟨I,(cap_convention D hu hc (h i).1 hφ).mpr hI⟩
  have ha := realize D hu hb freeHeat hc h hr hp
  refine ⟨ha,?_⟩
  intro φ hφ B hB
  obtain ⟨J,hJ⟩ := ha.2.2.1.2.2.2.2.2.1 φ hφ B hB
  exact ⟨J,(full_convention D hu hc ha.1.1 hφ).mp hJ⟩

variable {ξ : Ω → FiniteMeasure ℝ} {n : ℕ} {I : Inserts F n}

def insertTerms (S : ℝ≥0) (I : Inserts F n)
    (flow : WithTop ℝ≥0 → FiniteMeasure ℝ → ℝ × ℝ → ℝ) (φ : ℝ → ℝ) (ω : Ω) :=
  (∑ i, if I.time i ω < (S : WithTop ℝ≥0) then
    ∫ x, flow (I.time i ω) (I.mass i ω) (S,x) * φ x else 0) +
  ∑ i, if I.time i ω = (S : WithTop ℝ≥0) then ∫ y, φ y ∂(I.mass i ω).toMeasure else 0

include hc in
theorem inserted_formula (hS : S ≤ T) (hξ : Measurable[F 0] ξ)
    (h : ∀ i : ℕ, Capped D freeHeat T U (i+1 : ℝ) c (H i)
      (beforeInput I (startFlow ξ) impulseFlow))
    (hx : CapFormulas D S U c H X (backwardTest S) (insertStart S (heatTest S) ξ I))
    (hφ : Measurable φ) (hB : ∀ x, ‖φ x‖ ≤ B) :
    ∃ J, FullPair D S U (backwardTest S φ) c (patch (capTime D hu hb) H)
      (startRead ξ (heatTest S φ) + insertTerms S I impulseFlow φ)
      J (evaluate (stateAt (capTime D hu hb) S X) φ) := by
  have he : insertTerms S I impulseFlow φ =
      impulseRead S I (impulseTest (heatTest S φ)) :=
    funext fun ω => (impulse_duality I S hφ hB ω).symm
  rw [he]
  exact (original_noise D hu hb hc h
    (fun _ hf _ hb' => inserted_pairings D hu hb hc hS hξ hf hb' h) hx).2 φ hφ B hB

namespace Window
variable (V : Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)

include hc in
theorem inserted_formula (hS : S ≤ T) (hξ : Measurable[F 0] ξ)
    (h : ∀ i : ℕ, Capped D (V.pathDensity W bm).heat T U (i+1 : ℝ) c (H i)
      (beforeInput I (V.initial W ξ) (V.impulse W)))
    (hx : CapFormulas D S U c H X (V.test W S) (insertStart S (V.test W S) ξ I))
    (hs : ∀ᵐ ω ∂P, ∀ i, I.time i ω = (S : WithTop ℝ≥0) →
      ∀ᵐ y ∂(I.mass i ω).toMeasure, y ∈ V.V)
    (hφ : Measurable φ) (hB : ∀ x, ‖φ x‖ ≤ B) :
    ∃ J, FullPair D S U (V.test W S φ) c (patch (capTime D hu hb) H)
      (startRead ξ (V.test W S φ) + insertTerms S I (V.impulse W) φ)
      J (evaluate (stateAt (capTime D hu hb) S X) φ) := by
  have ha := V.inserted_state D hu hb hc W bm hS hξ h hx
  obtain ⟨J,hJ,he⟩ := ha.2.2.1.2.2.2.2.2.1 φ hφ B hB
  refine ⟨J,hJ,?_⟩
  filter_upwards [hs,he] with ω hw e
  simp only [insertStart,Pi.add_apply] at e ⊢
  rw [e,V.stopped_duality W bm I S hφ hB ω hw]
  rfl

end Window
end Unified.Theory10
