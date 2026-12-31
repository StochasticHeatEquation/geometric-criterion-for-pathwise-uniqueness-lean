import L43.Sequence

/-! Uniqueness permits a different representative of the random starting
measure. This matters when successive deterministic cuts are concatenated. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open scoped Unified.Conv
set_option maxHeartbeats 1200000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T s h l : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {ξ ν : Ω → FiniteMeasure ℝ} {Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    [F.IsComplete P] [F.IsRightContinuous]

open Unified.DotTakeover.L44


open Unified.Theory11.BandClosure Unified.DotTakeover
open Unified.Theory07.Killing (Wiener)
open FiniteTable
variable {n j : ℕ} {I : Inserts F n} {J : Inserts F j}
    {O : ℝ × ℝ} {X : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage} {z : Stage}

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem start_congr (A : Option (ℝ × ℝ)) (R : StableSources F T)
    {ω : Ω} (e : ξ ω = ν ω) :
    givenField A ξ R ω = givenField A ν R ω ∧
      ∀ s φ, givenStart A ξ R s φ ω = givenStart A ν R s φ ω := by
  induction R with
  | empty =>
    constructor
    · funext p
      simp only [givenField,e]
    intro s φ
    simp only [givenStart,givenValue,startRead,e]
  | density _ q _ _ ih =>
    constructor
    · simp only [givenField,Pi.add_apply,ih.1]
    intro s φ
    have h := ih.2 s φ
    simp only [givenStart,givenValue,Pi.add_apply] at h ⊢
    rw [h]
  | inserted _ I ih =>
    constructor
    · funext p
      simp only [givenField,beforeInput,ih.1]
    intro s φ
    have h := ih.2 s φ
    simp only [givenStart,givenValue,Pi.add_apply] at h ⊢
    rw [h]

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem evolution_unique {A : Option (ℝ × ℝ)} {R : StableSources F T}
    (g : StableEvolution D A T c u ξ R X)
    (f : StableEvolution D A T c v ν R Y) (e : ξ =ᵐ[P] ν) :
    (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 = v p.1 ω p.2) ∧
    ∀ s ≤ T, X s =ᵐ[P] Y s := by
  have h : HorizonFull D (stableHeat A) T univ c v (givenField A ξ R) := by
    obtain ⟨J,hJ,hf⟩ := f.2.1.2.2 T le_rfl
    refine ⟨f.2.1.1,f.2.1.2.1,J,hJ,?_⟩
    filter_upwards [e,hf] with ω he hw
    rwa [(start_congr A R he).1]
  obtain ⟨eq,hy⟩ := g.2.2.2.2.2 T le_rfl v h
  refine ⟨eq,fun s hs => hy s hs _ ?_⟩
  intro φ hm B hB
  obtain ⟨J,hJ,hf⟩ := (f.2.2.2.2.1 s hs).1 φ hm B hB
  refine ⟨J,hJ,?_⟩
  filter_upwards [e,hf] with ω he hw
  rwa [(start_congr A R he).2 s φ]

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.evolution_unique
