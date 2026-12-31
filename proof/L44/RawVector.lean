import L44.Statements

/-! The common interface between the uncompensated vector equation,
the scalar heat representation and the single-domain identity. -/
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

open Unified.Theory11.BandClosure (freeK free_meas free_atom killed_atom Solves)
open Unified.Theory10.Window (slab lag slab_meas)
variable {A : Heat} {K : RowK} {B : TestFamily} {G : Ω → ℝ × ℝ → ℝ}

def rawImpulse (A : Heat) (T : ℝ≥0) (U : Set ℝ) (δ M : ℝ)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) :=
  ∫ p in Ioc 0 T ×ˢ U ×ˢ Ioc δ M, p.2.2 • vecTest (drive A T c u) ω (stamp p) ∂D.N ω

/-- Only the full-horizon equality is used. Lean's Lp representative of
the vector difference is taken after subtracting the lower-tail drift. -/
def RawVector (A : Heat) (T : ℝ≥0) (U : Set ℝ) (δ M : ℝ)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (G : Ω → ℝ × ℝ → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, slice u ω p = G ω p +
    (rawImpulse D A T U δ M c u ω - vectorDrift a T U δ (drive A T c u) ω : Space) p

def VectorInput (A : Heat) (T : ℝ≥0) (U : Set ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  ∀ M δ : ℝ, 0 < δ → δ < M → ∀ u G, Solves D A T U δ M c u G →
    RawVector D A T U δ M c u G

def charge (a : Index) (δ : ℝ) (c u : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) (p : ST) :=
  cost a δ * c p.1 ω p.2 * vecTest u ω p

def RawField (K : RowK) (T : ℝ≥0) (U : Set ℝ) (δ M : ℝ)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (ξ : Law Ω) (q : Emission Ω) : Prop :=
  ∀ᵐ ω ∂P, ∀ᵐ z ∂box T univ, vecTest u ω z =
    origins (D.N ω) K 0 T U δ M c u ξ q ω z -
      act (box T univ) (spread K 0) (charge a δ c u ω) z

/-- Raw and damped equations refer to one solution at a time.
There are no positivity assumptions on its deposit or its field. -/
def Variation (K : RowK) (B : TestFamily) (T : ℝ≥0) (U : Set ℝ) (L : ℝ)
    (c : ℝ≥0 → Ω → ℝ → ℝ) (q : Emission Ω) : Prop :=
  ∀ M δ : ℝ, 0 < δ → δ < M → ∀ (u : ℝ≥0 → Ω → ℝ → ℝ) (ξ : Law Ω),
    PredictableField F u → Square P T univ u → RawField D K T U δ M c u ξ q →
    DampedField D K T U δ M L c u ξ q ∧ DampedRead D B T U δ M L c u ξ q

theorem from_vector_input (h : VectorInput D A T U c) (hd : 0 < δ) (hm : δ < M)
    (s : Band D A T U δ M c u G) : RawVector D A T U δ M c u G :=
  h M δ hd hm u G s

theorem raw_of_separate
    (h : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, slice u ω p =
      G ω p + rawImpulse D A T U δ M c u ω p - vectorDrift a T U δ (drive A T c u) ω p) :
    RawVector D A T U δ M c u G := by
  have hle : Clock.spaceTime T ≤ volume := by rw [spaceTime_eq]; exact Measure.restrict_le_self
  filter_upwards [h] with ω hw
  filter_upwards [hw,ae_mono hle (Lp.coeFn_sub (rawImpulse D A T U δ M c u ω)
    (vectorDrift a T U δ (drive A T c u) ω))] with p hp he
  rw [hp,he,Pi.sub_apply,add_sub_assoc]

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.from_vector_input
#print axioms Unified.DotTakeover.L44.raw_of_separate
