import L43.GraphLaws

/-! Competitors are required to solve the equations and agree across the
deterministic cuts. They need no upper process or comparison certificate.
Field gluing is in space-time, and state gluing is at deterministic times. -/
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

open Unified.Tail

def LocalPieces (P : Measure Ω) (steps : List Stage) (C : SegmentLaw Ω)
    (v : Field Ω) (ξ : Law Ω) (Y : State Ω) : Prop :=
  Y 0 =ᵐ[P] ξ ∧ ∀ z ∈ steps, ∃ w Z, C z (Y z.cut) w Z ∧
    (∀ s, 0 < s → s ≤ z.length → Z s =ᵐ[P] Y (z.cut+s)) ∧
    (∀ᵐ ω ∂P, ∀ᵐ p ∂box z.length univ, w p.1 ω p.2 = v (z.cut+p.1) ω p.2)

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem Scheduled.pieces (g : Scheduled F P G steps T C H u w ξ X Z) :
    LocalPieces P steps C u ξ X := by
  refine ⟨EventuallyEq.of_eq g.starts,?_⟩
  intro z hz
  obtain ⟨b,A,hb,_,ha,he⟩ := g.sections z hz
  refine ⟨b,A,hb,fun s hs ht => EventuallyEq.of_eq (ha s hs ht),?_⟩
  filter_upwards with ω
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
  rw [he p.1 hp.1.1 hp.1.2]

omit [IsProbabilityMeasure P] in
theorem pieces_unique {C' : SegmentLaw Ω} (hp : Plan G steps T)
    (g : LocalPieces P steps C u ξ X) (f : LocalPieces P steps C' v ξ Y)
    (one : ∀ z ∈ steps, ∀ x y b d A B, x =ᵐ[P] y → C z x b A → C' z y d B →
      (∀ᵐ ω ∂P, ∀ᵐ p ∂box z.length univ, b p.1 ω p.2 = d p.1 ω p.2) ∧
        ∀ s ≤ z.length, A s =ᵐ[P] B s) :
    (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 = v p.1 ω p.2) ∧
    ∀ s ≤ T, X s =ᵐ[P] Y s := by
  apply on_plan hp (g.1.trans f.1.symm)
  intro z hz h
  obtain ⟨b,A,hb,hs,he⟩ := g.2 z hz
  obtain ⟨d,B,hd,ht,hj⟩ := f.2 z hz
  obtain ⟨h1,h2⟩ := one z hz _ _ _ _ _ _ h hb hd
  constructor
  · filter_upwards [h1,he,hj] with ω hw hx hy
    filter_upwards [hw,hx,hy] with p e ex ey
    exact ex.symm.trans (e.trans ey)
  intro s hl hr
  exact (hs s hl hr).symm.trans ((h2 s hr).trans (ht s hl hr))

def MildOnly (D : MarkedPRM a P F) (O : Option (ℝ × ℝ)) (T : ℝ≥0)
    (c v : Field Ω) (ξ : Law Ω) (R : StableSources F T) (Y : State Ω) : Prop :=
  HorizonFull D (stableHeat O) T univ c v (givenField O ξ R) ∧
    ∀ s ≤ T, FullFormulas D s univ c v (Y s) (stableTest O s) (givenStart O ξ R s)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem mild_unique {R : StableSources F T} (g : StableEvolution D O T c u ξ R X)
    (f : MildOnly D O T c v ν R Y) (e : ξ =ᵐ[P] ν) :
    (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 = v p.1 ω p.2) ∧
    ∀ s ≤ T, X s =ᵐ[P] Y s := by
  have h : HorizonFull D (stableHeat O) T univ c v (givenField O ξ R) := by
    obtain ⟨J,hJ,hf⟩ := f.1.2.2
    refine ⟨f.1.1,f.1.2.1,J,hJ,?_⟩
    filter_upwards [e,hf] with ω he hw
    rwa [(start_congr O R he).1]
  obtain ⟨eq,hy⟩ := g.2.2.2.2.2 T le_rfl v h
  refine ⟨eq,fun s hs => hy s hs _ ?_⟩
  intro φ hm B hB
  obtain ⟨J,hJ,hf⟩ := f.2 s hs φ hm B hB
  refine ⟨J,hJ,?_⟩
  filter_upwards [e,hf] with ω he hw
  rwa [(start_congr O R he).2 s φ]

end Unified.Theory11.Restart43
