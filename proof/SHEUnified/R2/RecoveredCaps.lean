import Unified.Theory10.InsertRelease

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace SHEUnified.R2
open Unified.Theory10

/-- Choose both capped state families before applying removal. No
measurability in time is used in this selection. -/
theorem density_cap_states
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Unified.Stable.Index} (D : Unified.Stable.MarkedPRM a P F)
    {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    [F.IsComplete P] [F.IsRightContinuous]
    {T : ℝ≥0} {c : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ} (hc : Multiplier F U c L)
    {H H' : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {q : Ω × ℝ≥0 × ℝ → ℝ}
    (V : Unified.Theory10.Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)
    (hξ : Measurable[F 0] ξ) (hq : Density F P T q)
    (hk : ∀ i : ℕ, Capped D (V.pathDensity W bm).heat T U (i+1 : ℝ) c (H i)
      (V.initial W ξ + V.source W q))
    (hf : ∀ i : ℕ, Capped D freeHeat T U (i+1 : ℝ) c (H' i)
      (startFlow ξ + sourceFlow q))
    (ho : ∀ s ≤ T, V.BandData D W T s U c H H'
      (densityStart s (V.test W s) ξ q) (densityStart s (heatTest s) ξ q)) :
    ∃ X N : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ, ∀ s ≤ T,
        CapFormulas D s U c H (X s) (V.test W s) (densityStart s (V.test W s) ξ q) ∧
        CapFormulas D s U c H' (N s) (heatTest s) (densityStart s (heatTest s) ξ q) ∧
        V.Supported P (X s) (N s) (capTime D hu hb) s := by
  have h : ∀ s : ℝ≥0, ∃ X N : ℕ → Ω → FiniteMeasure ℝ, s ≤ T →
        CapFormulas D s U c H X (V.test W s) (densityStart s (V.test W s) ξ q) ∧
        CapFormulas D s U c H' N (heatTest s) (densityStart s (heatTest s) ξ q) ∧
        V.Supported P X N (capTime D hu hb) s := by
    intro s
    by_cases hs : s ≤ T
    · obtain ⟨N,hN,_,X,hX,hdom,_⟩ :=
        V.both_density D hu hb hc W bm hs hξ hq hk hf (ho s hs)
      exact ⟨X,N,fun _ => ⟨hX,hN,hdom⟩⟩
    · exact ⟨0,0,fun hst => (hs hst).elim⟩
  choose X N hXN using h
  exact ⟨X,N,hXN⟩

theorem inserted_cap_states
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Unified.Stable.Index} (D : Unified.Stable.MarkedPRM a P F)
    {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    [F.IsComplete P] [F.IsRightContinuous]
    {T : ℝ≥0} {c : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ} (hc : Multiplier F U c L)
    {H H' : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {n : ℕ} {I : Inserts F n}
    (V : Unified.Theory10.Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)
    (hξ : Measurable[F 0] ξ)
    (hk : ∀ i : ℕ, Capped D (V.pathDensity W bm).heat T U (i+1 : ℝ) c (H i)
      (beforeInput I (V.initial W ξ) (V.impulse W)))
    (hf : ∀ i : ℕ, Capped D freeHeat T U (i+1 : ℝ) c (H' i)
      (beforeInput I (startFlow ξ) impulseFlow))
    (hsupp : ∀ s ≤ T, ∀ᵐ ω ∂P, ∀ i, I.time i ω = (s : WithTop ℝ≥0) →
      ∀ᵐ x ∂(I.mass i ω).toMeasure, x ∈ V.V)
    (ho : ∀ s ≤ T, V.LocalInserts D W T s U c H H' ξ I) :
    ∃ X N : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ, ∀ s ≤ T,
        CapFormulas D s U c H (X s) (V.test W s) (insertStart s (V.test W s) ξ I) ∧
        CapFormulas D s U c H' (N s) (heatTest s) (insertStart s (heatTest s) ξ I) ∧
        V.Supported P (X s) (N s) (capTime D hu hb) s := by
  have h : ∀ s : ℝ≥0, ∃ X N : ℕ → Ω → FiniteMeasure ℝ, s ≤ T →
        CapFormulas D s U c H X (V.test W s) (insertStart s (V.test W s) ξ I) ∧
        CapFormulas D s U c H' N (heatTest s) (insertStart s (heatTest s) ξ I) ∧
        V.Supported P X N (capTime D hu hb) s := by
    intro s
    by_cases hs : s ≤ T
    · obtain ⟨N,hN,_,X,hX,hdom,_⟩ :=
        V.release_inserted D hu hb hc W bm hs hξ hk hf (hsupp s hs) (ho s hs)
      exact ⟨X,N,fun _ => ⟨hX,hN,hdom⟩⟩
    · exact ⟨0,0,fun hst => (hs hst).elim⟩
  choose X N hXN using h
  exact ⟨X,N,hXN⟩

end SHEUnified.R2
