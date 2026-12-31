import SHEUnified.R2.StableMatchedPair
import SHEUnified.R2.ZeroComparison
import SHEUnified.R2.RestartMask
import Unified.LinearInputs16.MarkEntry
import Unified.TailGood
import Unified.ClockStop

/-! Physical lower-cutoff equations and interfaces for comparison.
The cutoff parameter belongs to the noise region. The drift retains
the upper tail at M, including when the lower cutoff varies. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} {q r : Ω × ℝ≥0 × ℝ → ℝ}
    {K H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}

abbrev Fields (Ω : Type*) := ℕ → ℝ≥0 → Ω → ℝ → ℝ
abbrev Measures (Ω : Type*) := ℕ → Ω → FiniteMeasure ℝ
abbrev Law (Ω : Type*) := Ω → FiniteMeasure ℝ
abbrev Emission (Ω : Type*) := Ω × ℝ≥0 × ℝ → ℝ

def Band (A : Heat) (T : ℝ≥0) (U : Set ℝ) (δ M : ℝ) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (G : Ω → ℝ × ℝ → ℝ) : Prop :=
  PredictableField F u ∧ Square P T univ u ∧
  ∀ S ≤ T, ∃ X, Jump Conv.basis D (drive A S c u) 0 S (bandSet U (Ioc δ M)) X ∧
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime S,
      slice u ω p = G ω p + (X S ω - vectorDrift a S U M (drive A S c u) ω : Space) p

def stripOrder (P : Measure Ω) (T : ℝ≥0) (u v : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ u p.1 ω p.2 ∧ u p.1 ω p.2 ≤ v p.1 ω p.2

/-- The terminal assertion needed from a *single* finite evolution.
Its two integrals are pathwise raw PRM readings with the full lower-tail
correction. Each Borel ring test and time has its own exceptional set. -/
def TestOrder (I : ℝ × ℝ) (T : ℝ≥0) (U : Set ℝ) (δ M : ℝ)
    (c u v : ℝ≥0 → Ω → ℝ → ℝ) (ξ ν : Law Ω) (q r : Emission Ω) : Prop :=
  ∀ S ≤ T, ∀ E ∈ ringSets, ∀ᵐ ω ∂P,
    let f := (openInterval I).test Wiener S (oneSet E)
    let g := heatTest S (oneSet E)
    let x := rawRead D S U δ M f c u (startRead ξ f + sourceRead S f q) ω
    let y := rawRead D S U δ M g c v (startRead ν g + sourceRead S g r) ω
    0 ≤ x ∧ x ≤ y

def ValidCut (ε : ℕ → ℝ) (M : ℝ) : Prop :=
  (∀ j, 0 < ε j) ∧ (∀ j, ε j < M) ∧ Tendsto ε atTop (𝓝 0)

def BandLimits (A : Heat) (T : ℝ≥0) (U : Set ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
    (G : Ω → ℝ × ℝ → ℝ) (K : Fields Ω) : Prop :=
  ∀ i : ℕ, ∀ ε : ℕ → ℝ, ValidCut ε (i+1 : ℝ) → ∀ h : Fields Ω,
    (∀ j, Band D A T U (ε j) (i+1 : ℝ) c (h j) G) → FieldLimit F P T h (K i)

/-- All the fields in a chain are chosen before any observation time. -/
structure Chain (A : Heat) (T : ℝ≥0) (U : Set ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
    (G : Ω → ℝ × ℝ → ℝ) (H : Fields Ω) : Prop where
  caps : ∀ i : ℕ, Capped D A T U (i+1 : ℝ) c (H i) G
  bands : ∀ i : ℕ, ∃ ε : ℕ → ℝ, ∃ h : Fields Ω, ValidCut ε (i+1 : ℝ) ∧
    (∀ j, Band D A T U (ε j) (i+1 : ℝ) c (h j) G) ∧ FieldLimit F P T h (H i)

def Solvable (A : Heat) (T : ℝ≥0) (U : Set ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
    (G : Ω → ℝ × ℝ → ℝ) : Prop :=
  ∀ M δ : ℝ, 0 < δ → δ < M → ∃ u, Band D A T U δ M c u G

def FiniteOrder (I : ℝ × ℝ) (T : ℝ≥0) (U : Set ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
    (ξ ν : Law Ω) (q r : Emission Ω) : Prop :=
  ∀ M δ : ℝ, 0 < δ → δ < M → ∀ u v,
    Band D (stableHeat (some I)) T U δ M c u
      ((openInterval I).initial Wiener ξ + (openInterval I).source Wiener q) →
    Band D freeHeat T U δ M c v (startFlow ν + sourceFlow r) →
    stripOrder P T u v ∧ TestOrder D I T U δ M c u v ξ ν q r

/-- Only the initial masses and the time-space mass and energy of the
input densities will ever be localized. No condition on their expectations
appears in the data. -/
structure PairData (F : Filtration ℝ≥0 m) (P : Measure Ω) (I : ℝ × ℝ) (T : ℝ≥0)
    (ξ ν : Law Ω) (q r : Emission Ω) : Prop where
  x : Measurable[F 0] ξ
  y : Measurable[F 0] ν
  start : ∀ᵐ ω ∂P, (ξ ω).toMeasure ≤ (ν ω).toMeasure
  support : ∀ᵐ ω ∂P, ∀ᵐ z ∂(ξ ω).toMeasure, z ∈ (openInterval I).V
  left : Density F P T q
  right : Density F P T r
  sqLeft : ∀ᵐ ω ∂P, MemLp (fun p => q (ω,p)) 2 (box T univ)
  sqRight : ∀ᵐ ω ∂P, MemLp (fun p => r (ω,p)) 2 (box T univ)
  source : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ q (ω,p) ∧ q (ω,p) ≤ r (ω,p) ∧
    (p.2 ∉ (openInterval I).V → q (ω,p) = 0)

theorem chain_of_limits {A : Heat} {G : Ω → ℝ × ℝ → ℝ}
    (hs : Solvable D A T U c G)
    (hk : ∀ i : ℕ, Capped D A T U (i+1 : ℝ) c (K i) G)
    (hl : BandLimits D A T U c G K) : Chain D A T U c G K := by
  refine ⟨hk,?_⟩
  intro i
  let ε := fun j : ℕ => (1 : ℝ) / ((j:ℝ) + 2)
  have hε : ValidCut ε (i+1 : ℝ) := by
    refine ⟨fun j => by unfold ε; positivity,?_,?_⟩
    · intro j
      have h : ε j < 1 := by
        apply (div_lt_iff₀ (by positivity : 0 < (j:ℝ)+2)).mpr
        linarith [Nat.cast_nonneg (α := ℝ) j]
      exact h.trans_le (le_add_of_nonneg_left (Nat.cast_nonneg i))
    have ht : Tendsto (fun j : ℕ => (j:ℝ) + 2) atTop atTop :=
      tendsto_atTop_mono (fun j => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
    exact tendsto_const_nhds.div_atTop ht
  choose h hh using fun j => hs _ _ (hε.1 j) (hε.2.1 j)
  exact ⟨ε,h,hε,hh,hl i ε hε h hh⟩

end Unified.DotTakeover.L44
