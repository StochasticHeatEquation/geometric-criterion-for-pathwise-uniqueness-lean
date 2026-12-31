import KilledEntry45

/-! Transport of the physical whole-line equation of R2 to its supported
mark set. This uses the existing StableEvolution with all deterministic
states retained. No identification with a missing historical definition
of LocalMixed is asserted here. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail Unified.Conv
open scoped Unified.Conv
open SHEUnified.R2
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {U : Set ℝ} {c u : ℝ≥0 → Ω → ℝ → ℝ} {T s : ℝ≥0} {L : ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {Y : ℝ≥0 → Ω → FiniteMeasure ℝ}

omit [IsProbabilityMeasure P] in
theorem coord_support45 (A : Heat) (hc : Multiplier F U c L) (s : ℝ≥0)
    (u : ℝ≥0 → Ω → ℝ → ℝ) (i : Conv.indices) :
    markPart s U (Ioi 0) (coordTest Conv.basis (drive A s c u) i) =
      markPart s univ (Ioi 0) (coordTest Conv.basis (drive A s c u) i) := by
  funext z
  by_cases hy : z.2.2.1 ∈ U
  · simp only [markPart,indicator,mem_prod,hy,mem_univ]
  simp [markPart,indicator,coordTest,vecTest,drive_supp A hc s u _ _ _ hy]

theorem Full.restrict45 {A : Heat} {G : Ω → ℝ × ℝ → ℝ}
    (h : Full D A T univ c u G) (hc : Multiplier F U c L) :
    Full D A T U c u G := by
  refine ⟨h.1,h.2.1,?_⟩
  intro s hs
  obtain ⟨M,hM,hread⟩ := h.2.2 s hs
  refine ⟨M,⟨hM.1,hM.2.1,?_⟩,hread⟩
  intro i
  rw [slice_eq Conv.basis _ _ _ (Subset.refl (Ioi (0:ℝ))),coord_support45 A hc]
  exact read_jump D Conv.basis (Subset.refl (Ioi (0:ℝ))) hM i

theorem FullFormulas.restrict45 {K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ}
    {Z : (ℝ → ℝ) → Ω → ℝ} {N : Ω → FiniteMeasure ℝ}
    (h : FullFormulas D s univ c u N K Z) (hc : Multiplier F U c L) :
    FullFormulas D s U c u N K Z := by
  intro φ hm B hb
  obtain ⟨J,hj,he⟩ := h φ hm B hb
  refine ⟨J,?_,he⟩
  rw [Window.driver45 hc.supp]
  rw [Window.driver45 (U := univ) (c := c) (fun _ _ _ h => (h trivial).elim)] at hj
  exact hj

/-- Transfer the original all-mark equation and all tests to the
supported region, retaining exactly Y s, including at s = 0. -/
theorem whole_data45 {R : StableSources F T} (h : StableEvolution D none T c u ξ R Y)
    (hc : Multiplier F U c L) (h0 : Y 0 =ᵐ[P] ξ)
    (heq : givenField none ξ R = startFlow ξ)
    (href : ∀ t φ, givenStart none ξ R t φ = startRead ξ (heatTest t φ)) :
    Full D freeHeat T U c u (startFlow (Y 0) + sourceFlow 0) ∧
      ∀ s ≤ T, FullFormulas D s U c u (Y s) (heatTest s)
        (densityStart s (heatTest s) (Y 0) 0) := by
  have hf : Full D freeHeat T U c u (givenField none ξ R) := Full.restrict45 h.2.1 hc
  rw [heq] at hf
  constructor
  · refine ⟨hf.1,hf.2.1,?_⟩
    intro t ht
    obtain ⟨M,hM,he⟩ := hf.2.2 t ht
    refine ⟨M,hM,?_⟩
    filter_upwards [he,h0] with ω hw hω
    filter_upwards [hw] with p hp
    simpa [startFlow,sourceFlow,hω] using hp
  intro t ht φ hm B hb
  have htest : FullFormulas D t U c u (Y t) (heatTest t) (givenStart none ξ R t) :=
    FullFormulas.restrict45 ((h.2.2.2.2.1 t ht).1) hc
  obtain ⟨J,hj,he⟩ := htest φ hm B hb
  refine ⟨J,hj,?_⟩
  filter_upwards [he,h0] with ω hw hω
  simpa [densityStart,sourceRead,startRead,hω,href] using hw

theorem whole_read45 (h : StableEvolution D none T c u ξ .empty Y)
    (hc : Multiplier F U c L) (h0 : Y 0 =ᵐ[P] ξ) :
    Full D freeHeat T U c u (startFlow (Y 0) + sourceFlow 0) ∧
      ∀ s ≤ T, FullFormulas D s U c u (Y s) (heatTest s)
        (densityStart s (heatTest s) (Y 0) 0) := by
  refine whole_data45 h hc h0 ?_ (fun _ _ => rfl)
  funext ω p
  exact free_start_kernel (ξ ω) p.1 p.2

theorem whole_zero_density45 (d : Density F P T 0)
    (h : StableEvolution D none T c u ξ (originalSources (.density .empty 0 d)) Y)
    (hc : Multiplier F U c L) (h0 : Y 0 =ᵐ[P] ξ) :
    Full D freeHeat T U c u (startFlow (Y 0) + sourceFlow 0) ∧
      ∀ s ≤ T, FullFormulas D s U c u (Y s) (heatTest s)
        (densityStart s (heatTest s) (Y 0) 0) := by
  refine whole_data45 h hc h0 ?_ ?_
  · funext ω p
    simp [originalSources,givenField,densityKernel,free_start_kernel,startFlow]
  intro t φ
  funext ω
  simp [originalSources,givenStart,givenValue,sourceRead,stableTest]

end Unified.Theory10
