import Unified.Theory10.StateLift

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

/-- On the given horizon the density patch is fixed independently of the
observation time. The state part below concerns only the deterministic S. -/
def Realized (A : Heat) (T S : ℝ≥0) (c : ℝ≥0 → Ω → ℝ → ℝ)
    (H : ℕ → ℝ≥0 → Ω → ℝ → ℝ) (X : ℕ → Ω → FiniteMeasure ℝ)
    (G : Ω → ℝ × ℝ → ℝ) (K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ) (Z : (ℝ → ℝ) → Ω → ℝ) : Prop :=
  let σ := capTime D hu hb
  Full D A T U c (patch σ H) G ∧
  (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, ∀ i, (p.1 : WithTop ℝ≥0) ≤ σ i ω →
    patch σ H p.1 ω p.2 = H i p.1 ω p.2) ∧
  AtTime D hu hb A T S c H X G K Z ∧
  ∀ w Y', Full D A T U c w G → FullFormulas D S U c w Y' K Z →
    ∀ᵐ ω ∂P, stateAt σ S X ω = Y' ω ∧
      ∀ᵐ p ∂box T univ, patch σ H p.1 ω p.2 = w p.1 ω p.2

include hc in
theorem realize (h : ∀ i : ℕ, Capped D A T U (i+1 : ℝ) c (H i) G)
    (hr : AllReadings D hu hb A T S c H G K Z) (hx : CapFormulas D S U c H X K Z) :
    Realized D hu hb A T S c H X G K Z := by
  have ha := measure_lift D hu hb A hr hx
  have hf := patch_full D hu hb A hc h
  refine ⟨hf,(cap_patch D hu hb A hc h).2,ha,?_⟩
  intro w Y' hw hy
  exact (ha.2.2.2.2.2.2 w Y' hw hy).and (full_unique D hu hb A hc hf hw)

/-- Positive initial measures and inserted masses are paired with the
backward test at time zero and at their own insertion times respectively. -/
def densityStart (S : ℝ≥0) (K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ)
    (ξ : Ω → FiniteMeasure ℝ) (q : Ω × ℝ≥0 × ℝ → ℝ) (φ : ℝ → ℝ) :=
  startRead ξ (K φ) + sourceRead S (K φ) q

def insertStart {n : ℕ} (S : ℝ≥0) (K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ)
    (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) (φ : ℝ → ℝ) :=
  startRead ξ (K φ) + impulseRead S I (impulseTest (K φ))

variable {ξ : Ω → FiniteMeasure ℝ} {n : ℕ} {I : Inserts F n} {q : Ω × ℝ≥0 × ℝ → ℝ}

include hc in
theorem density_state (hS : S ≤ T) (hξ : Measurable[F 0] ξ) (hq : Density F P T q)
    (h : ∀ i : ℕ, Capped D freeHeat T U (i+1 : ℝ) c (H i) (startFlow ξ + sourceFlow q))
    (hx : CapFormulas D S U c H X (heatTest S) (densityStart S (heatTest S) ξ q)) :
    Realized D hu hb freeHeat T S c H X (startFlow ξ + sourceFlow q) (heatTest S)
      (densityStart S (heatTest S) ξ q) :=
  realize D hu hb freeHeat hc h
    (fun _ hφ _ hB => density_pairings D hu hb hc hS hξ hq hφ hB h) hx

include hc in
theorem inserted_state (hS : S ≤ T) (hξ : Measurable[F 0] ξ)
    (h : ∀ i : ℕ, Capped D freeHeat T U (i+1 : ℝ) c (H i)
      (beforeInput I (startFlow ξ) impulseFlow))
    (hx : CapFormulas D S U c H X (heatTest S) (insertStart S (heatTest S) ξ I)) :
    Realized D hu hb freeHeat T S c H X (beforeInput I (startFlow ξ) impulseFlow)
      (heatTest S) (insertStart S (heatTest S) ξ I) :=
  realize D hu hb freeHeat hc h
    (fun _ hφ _ hB => inserted_pairings D hu hb hc hS hξ hφ hB h) hx

namespace Window
variable (V : Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)

include hc in
theorem density_state (hS : S ≤ T) (hξ : Measurable[F 0] ξ) (hq : Density F P T q)
    (h : ∀ i : ℕ, Capped D (V.pathDensity W bm).heat T U (i+1 : ℝ) c (H i)
      (V.initial W ξ + V.source W q))
    (hx : CapFormulas D S U c H X (V.test W S) (densityStart S (V.test W S) ξ q)) :
    Realized D hu hb (V.pathDensity W bm).heat T S c H X (V.initial W ξ + V.source W q)
      (V.test W S) (densityStart S (V.test W S) ξ q) :=
  realize D hu hb _ hc h
    (fun _ hφ _ hB => V.density_readings D hu hb hc W bm hS hξ hq hφ hB h) hx

include hc in
theorem inserted_state (hS : S ≤ T) (hξ : Measurable[F 0] ξ)
    (h : ∀ i : ℕ, Capped D (V.pathDensity W bm).heat T U (i+1 : ℝ) c (H i)
      (beforeInput I (V.initial W ξ) (V.impulse W)))
    (hx : CapFormulas D S U c H X (V.test W S) (insertStart S (V.test W S) ξ I)) :
    Realized D hu hb (V.pathDensity W bm).heat T S c H X
      (beforeInput I (V.initial W ξ) (V.impulse W)) (V.test W S)
      (insertStart S (V.test W S) ξ I) :=
  realize D hu hb _ hc h
    (fun _ hφ _ hB => V.inserted_readings D hu hb hc W bm hS hξ hφ hB h) hx

end Window
end Unified.Theory10
