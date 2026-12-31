import Unified.Theory10.StateDensity

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified.Theory10

/-- A single adapted process, frozen after T, and a single predictable field.
State equalities are almost sure for each given deterministic time. -/
def Removal
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Unified.Stable.Index} (D : Unified.Stable.MarkedPRM a P F)
    {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    (A : Heat) (T : ℝ≥0) (c : ℝ≥0 → Ω → ℝ → ℝ)
    (H : ℕ → ℝ≥0 → Ω → ℝ → ℝ) (X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ)
    (G : Ω → ℝ × ℝ → ℝ) (K : ℝ≥0 → (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ)
    (Z : ℝ≥0 → (ℝ → ℝ) → Ω → ℝ) : Prop :=
  let σ := capTime D hu hb
  let Y := stateProcess σ T X
  let u := patch σ H
  Adapted F Y ∧ Full D A T U c u G ∧
  (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, ∀ i, (p.1 : WithTop ℝ≥0) ≤ σ i ω →
    u p.1 ω p.2 = H i p.1 ω p.2) ∧
  (∀ w, Full D A T U c w G → ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 = w p.1 ω p.2) ∧
  ((∀ i, ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ H i p.1 ω p.2) →
    ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ u p.1 ω p.2) ∧
  (∀ s ≤ T,
    (∀ᵐ ω ∂P, ∀ i, (s : WithTop ℝ≥0) < σ i ω → Y s ω = X s i ω) ∧
    FullFormulas D s U c u (Y s) (K s) (Z s) ∧
    ∀ w Y', Full D A T U c w G → FullFormulas D s U c w Y' (K s) (Z s) → Y s =ᵐ[P] Y') ∧
  ∀ (H' : ℕ → ℝ≥0 → Ω → ℝ → ℝ) (X' : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ),
    (∀ i, ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ H i p.1 ω p.2 ∧ H i p.1 ω p.2 ≤ H' i p.1 ω p.2) →
    (∀ s ≤ T, ∀ i, ∀ᵐ ω ∂P, (X s i ω).toMeasure ≤ (X' s i ω).toMeasure) →
    ∀ s ≤ T, Ordered P T (Y s) (stateProcess σ T X' s) u (patch σ H')

theorem assemble_removal
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Unified.Stable.Index} (D : Unified.Stable.MarkedPRM a P F)
    {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    [F.IsComplete P] [F.IsRightContinuous]
    {T : ℝ≥0} {c : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ} (A : Heat) (hc : Multiplier F U c L)
    {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ}
    {G : Ω → ℝ × ℝ → ℝ} {K : ℝ≥0 → (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ}
    {Z : ℝ≥0 → (ℝ → ℝ) → Ω → ℝ}
    (h : ∀ s ≤ T, Realized D hu hb A T s c H (X s) G (K s) (Z s)) :
    Removal D hu hb A T c H X G K Z := by
  have hp := adapted_patch D hu hb A (Ks := K) (Zs := Z) (Xs := X) h
  refine ⟨hp.1, hp.2.1, (h T le_rfl).2.1, ?_, ?_, ?_, ?_⟩
  · intro w hw
    exact full_unique D hu hb A hc hp.2.1 hw
  · intro hn
    exact positive_patch D hu hb (H := H) (T := T)
      (fun i => (hn i).mono fun _ hω => hω.mono fun _ hv _ => hv)
  · intro s hs
    exact (hp.2.2 s hs).2
  · intro H' X' hf hx s hs
    have ho := patch_order D hu hb (T := T) (S := s) (X := X s) (X' := X' s)
      (H := H) (H' := H')
      (fun i => (hx s hs i).mono fun _ hω _ => hω)
      (fun i => (hf i).mono fun _ hω => hω.mono fun _ hv _ => hv)
    simpa only [stateProcess, min_eq_left hs] using ho

theorem free_density_removal
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Unified.Stable.Index} (D : Unified.Stable.MarkedPRM a P F)
    {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    [F.IsComplete P] [F.IsRightContinuous]
    {T : ℝ≥0} {c : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ} (hc : Multiplier F U c L)
    {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {q : Ω × ℝ≥0 × ℝ → ℝ}
    (hξ : Measurable[F 0] ξ) (hq : Density F P T q)
    (h : ∀ i : ℕ, Capped D freeHeat T U (i+1 : ℝ) c (H i)
      (startFlow ξ + sourceFlow q))
    (hx : ∀ s ≤ T, CapFormulas D s U c H (X s) (heatTest s)
      (densityStart s (heatTest s) ξ q)) :
    Removal D hu hb freeHeat T c H X
      (startFlow ξ + sourceFlow q)
      heatTest (fun s => densityStart s (heatTest s) ξ q) := by
  apply assemble_removal D hu hb freeHeat hc
  intro s hs
  exact density_state D hu hb hc hs hξ hq h (hx s hs)

theorem free_inserted_removal
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Unified.Stable.Index} (D : Unified.Stable.MarkedPRM a P F)
    {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    [F.IsComplete P] [F.IsRightContinuous]
    {T : ℝ≥0} {c : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ} (hc : Multiplier F U c L)
    {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {n : ℕ} {I : Inserts F n}
    (hξ : Measurable[F 0] ξ)
    (h : ∀ i : ℕ, Capped D freeHeat T U (i+1 : ℝ) c (H i)
      (beforeInput I (startFlow ξ) impulseFlow))
    (hx : ∀ s ≤ T, CapFormulas D s U c H (X s) (heatTest s)
      (insertStart s (heatTest s) ξ I)) :
    Removal D hu hb freeHeat T c H X
      (beforeInput I (startFlow ξ) impulseFlow)
      heatTest (fun s => insertStart s (heatTest s) ξ I) := by
  apply assemble_removal D hu hb freeHeat hc
  intro s hs
  exact inserted_state D hu hb hc hs hξ h (hx s hs)

theorem killed_density_removal
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Unified.Stable.Index} (D : Unified.Stable.MarkedPRM a P F)
    {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    [F.IsComplete P] [F.IsRightContinuous]
    {T : ℝ≥0} {c : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ} (hc : Multiplier F U c L)
    {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {q : Ω × ℝ≥0 × ℝ → ℝ}
    (V : Unified.Theory10.Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)
    (hξ : Measurable[F 0] ξ) (hq : Density F P T q)
    (h : ∀ i : ℕ, Capped D (V.pathDensity W bm).heat T U (i+1 : ℝ) c (H i)
      (V.initial W ξ + V.source W q))
    (hx : ∀ s ≤ T, CapFormulas D s U c H (X s) ((V.test W) s)
      (densityStart s ((V.test W) s) ξ q)) :
    Removal D hu hb (V.pathDensity W bm).heat T c H X
      (V.initial W ξ + V.source W q)
      (V.test W) (fun s => densityStart s ((V.test W) s) ξ q) := by
  apply assemble_removal D hu hb (V.pathDensity W bm).heat hc
  intro s hs
  exact V.density_state D hu hb hc W bm hs hξ hq h (hx s hs)

theorem killed_inserted_removal
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Unified.Stable.Index} (D : Unified.Stable.MarkedPRM a P F)
    {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    [F.IsComplete P] [F.IsRightContinuous]
    {T : ℝ≥0} {c : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ} (hc : Multiplier F U c L)
    {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {n : ℕ} {I : Inserts F n}
    (V : Unified.Theory10.Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)
    (hξ : Measurable[F 0] ξ)
    (h : ∀ i : ℕ, Capped D (V.pathDensity W bm).heat T U (i+1 : ℝ) c (H i)
      (beforeInput I (V.initial W ξ) (V.impulse W)))
    (hx : ∀ s ≤ T, CapFormulas D s U c H (X s) ((V.test W) s)
      (insertStart s ((V.test W) s) ξ I)) :
    Removal D hu hb (V.pathDensity W bm).heat T c H X
      (beforeInput I (V.initial W ξ) (V.impulse W))
      (V.test W) (fun s => insertStart s ((V.test W) s) ξ I) := by
  apply assemble_removal D hu hb (V.pathDensity W bm).heat hc
  intro s hs
  exact V.inserted_state D hu hb hc W bm hs hξ h (hx s hs)

end SHEUnified.R2

