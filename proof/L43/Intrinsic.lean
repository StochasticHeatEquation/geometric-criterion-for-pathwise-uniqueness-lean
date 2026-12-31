import L43.LocalUnique
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43
open Unified.DotTakeover Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
set_option maxHeartbeats 1400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {U : Set ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} {T s : ℝ≥0} {L : ℝ}
    {ξ : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {steps : List Stage}
    {z : Stage} {A : Calendar45} {t : ℝ≥0} {W : WhiteNoise P F} {R : Noise45 Ω}

open RegularizedBounds (mass)
open Unified.Gaussian (pair)
open Unified.Resolve
open Unified.Theory10.Window

open Unified.Conv Unified.Couple.Lip
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.Theory11.White43
open scoped Unified.Conv
variable {ν : Law Ω} {I : ℝ × ℝ} [F.IsComplete P] [F.IsRightContinuous]


open Unified.Theory11.BandClosure
open FiniteTable
variable {l h : ℝ≥0} {n j : ℕ} {B : Inserts F n} {B' : Inserts F j} {φ : ℝ → ℝ}
    {M : ℝ≥0 → Ω → ℝ} {E : ℝ≥0 → (ℝ → ℝ) → Ω → ℝ}


open DensityCut
variable {q r : Emission Ω} {O : Option (ℝ × ℝ)} {hO : ValidDomain O}
    {w : ScalarField Ω} {Z : State Ω}

variable {C : SegmentLaw Ω} {H : GlobalLaw Ω}
open Classical

def mildTableLaw (D : MarkedPRM a P F) (c : Field Ω) (B : Inserts F n) : SegmentLaw Ω :=
  fun z η w Z => MildOnly (Shift.prm D z.cut) (some z.domain) z.length (rel z.cut c)
    w η (.inserted .empty (FiniteTable.window z.cut z.length B)) Z

def mildDensityLaw (D : MarkedPRM a P F) (c : Field Ω) (q : Emission Ω) : SegmentLaw Ω :=
  fun z η w Z => ∃ hq : Density (restart F z.cut) P z.length (laterSource z.cut q),
    MildOnly (Shift.prm D z.cut) (some z.domain) z.length (rel z.cut c) w η
      (originalSources (.density .empty (laterSource z.cut q) hq)) Z

structure UniqueSolution (P : Measure Ω) (G : Set (ℝ≥0 × ℝ)) (steps : List Stage)
    (T : ℝ≥0) (C : SegmentLaw Ω) (ξ : Law Ω) (u : Field Ω) (X : State Ω) : Prop where
  solves : LocalPieces P steps C u ξ X
  outside : Outside P G T u
  unique : ∀ v Y, LocalPieces P steps C v ξ Y →
    (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 = v p.1 ω p.2) ∧
    ∀ s ≤ T, X s =ᵐ[P] Y s

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem Scheduled.characterize {C' : SegmentLaw Ω} (g : Scheduled F P G steps T C H u w ξ X Z)
    (hp : Plan G steps T) (hz : ZeroSection P C)
    (weak : ∀ z x b A, C z x b A → C' z x b A)
    (one : ∀ z ∈ steps, ∀ x y b d A B, x =ᵐ[P] y → C z x b A → C' z y d B →
      (∀ᵐ ω ∂P, ∀ᵐ p ∂box z.length univ, b p.1 ω p.2 = d p.1 ω p.2) ∧
        ∀ s ≤ z.length, A s =ᵐ[P] B s) :
    UniqueSolution P G steps T C' ξ u X := by
  refine ⟨⟨g.pieces.1,?_⟩,g.outside hp hz,fun _ _ f => pieces_unique hp g.pieces f one⟩
  intro z h
  obtain ⟨b,A,hb,hs⟩ := g.pieces.2 z h
  exact ⟨b,A,weak _ _ _ _ hb,hs⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem mild_of_stable {R : StableSources F T} (g : StableEvolution D O T c u ξ R X) :
    MildOnly D O T c u ξ R X :=
  ⟨⟨g.2.1.1,g.2.1.2.1,g.2.1.2.2 T le_rfl⟩,fun s hs => (g.2.2.2.2.1 s hs).1⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem Scheduled.stable_tables_solution
    (g : Scheduled F P G steps T (tableLaw D c B) H u w ξ X Z) (hp : Plan G steps T) :
    UniqueSolution P G steps T (mildTableLaw D c B) ξ u X ∧ markedOutside D G T u := by
  have h := table_zero D c B
  refine ⟨g.characterize hp h (fun _ _ _ _ f => mild_of_stable f) ?_,
    (g.outside hp h).at_marks D hp g.pred⟩
  exact fun _ _ _ _ _ _ _ _ e f k => mild_unique f k e

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem Scheduled.stable_density_solution
    (g : Scheduled F P G steps T (densityLaw D c q) H u w ξ X Z) (hp : Plan G steps T) :
    UniqueSolution P G steps T (mildDensityLaw D c q) ξ u X ∧ markedOutside D G T u := by
  have h := density_zero_section D c q
  refine ⟨g.characterize hp h ?_ ?_,(g.outside hp h).at_marks D hp g.pred⟩
  · rintro z x b A ⟨h,f⟩
    exact ⟨h,mild_of_stable f⟩
  rintro z _ x y b d A A' e ⟨_,f⟩ ⟨_,k⟩
  exact mild_unique f k e

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem UniqueSolution.all_marks (D : MarkedPRM a P F)
    (g : UniqueSolution P G steps T C ξ u X) (f : LocalPieces P steps C v ξ Y)
    (hu : PredictableField F u) (hv : PredictableField F v) :
    ∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → p.1 ∈ Ioc 0 T → u p.1 ω p.2.1 = v p.1 ω p.2.1 :=
  predictable_equal_at_atoms D hu hv (g.unique v Y f).1

theorem Scheduled.white_tables_solution
    (g : Scheduled F P G steps T (whiteLaw W c B) H u w ξ X Z) (hp : Plan G steps T)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L) :
    UniqueSolution P G steps T (whiteLaw W c B) ξ u X := by
  apply g.characterize hp (white_table_zero W c B) (fun _ _ _ _ f => f)
  rintro z _ x y b d A A' e ⟨_,_,h1,h2,rfl⟩ ⟨_,_,h3,h4,rfl⟩
  have p : PredictableField (restart F z.cut) (later z.cut c) :=
    Shift.realField (τ := fun _ => z.cut) (isStoppingTime_const F z.cut) pc
  exact white_law_unique p hL (fun s => hc (z.cut+s)) h1 h3 h2 h4 e

theorem Scheduled.white_density_solution
    (g : Scheduled F P G steps T (whiteDensityLaw W c q) H u w ξ X Z) (hp : Plan G steps T)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L) :
    UniqueSolution P G steps T (whiteDensityLaw W c q) ξ u X := by
  apply g.characterize hp (white_density_zero W c q) (fun _ _ _ _ f => f)
  rintro z _ x y b d A A' e ⟨_,_,h1,h2,rfl⟩ ⟨_,_,h3,h4,rfl⟩
  have p : PredictableField (restart F z.cut) (later z.cut c) :=
    Shift.realField (τ := fun _ => z.cut) (isStoppingTime_const F z.cut) pc
  exact white_emission_unique p hL (fun s => hc (z.cut+s)) h1 h3 h2 h4 e

end Unified.Theory11.Restart43
