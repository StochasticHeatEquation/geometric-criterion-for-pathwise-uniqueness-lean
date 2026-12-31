import L43.TableSource
import L44.History
import SHEUnified.R2.OpeningMass

/-! Compare the killed segment to the specified free path by uniqueness.
Every input uses the original coefficient, even if its bound is only a.e. -/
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

include hu hb in
theorem table_segment (hl : l+h ≤ T)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (g : StableEvolution D none T c v ν (.inserted .empty J) Y)
    (hx : Measurable[F l] ξ) (hi : under P ξ (Y l))
    (hsupp : ∀ᵐ ω ∂P, ∀ i, (l : WithTop ℝ≥0) < I.time i ω →
      I.time i ω ≤ ((l+h : ℝ≥0) : WithTop ℝ≥0) →
      ∀ᵐ x ∂(I.mass i ω).toMeasure, x ∈ (openInterval O).V)
    (ho : OrderedImpulses P T I J) (pairs : IdentityPair O h) :
    ∃ w Z, StableEvolution (Shift.prm D l) (some O) h (rel l c) w ξ
      (.inserted .empty (FiniteTable.window l h I)) Z ∧
      stripOrder P h w (rel l v) ∧ ∀ s ≤ h, under P (Z s) (Y (l+s)) := by
  obtain ⟨hf,hr⟩ := table_restart D hu hb J hl pc hL hbound g
  have hp : PredictableField (restart F l) (rel l c) :=
    Shift.realField (τ := fun _ => l) (isStoppingTime_const F l) pc
  obtain ⟨w,u,Z,Z',hw,hu',e⟩ := ordered_tables (Shift.prm D l) hu hb
    (FiniteTable.window l h I) (FiniteTable.window l h J) O hp hL
    (later_bound hl hbound) (start_known hx) (start_known (g.1 l))
    (supported hsupp) hi (FiniteTable.ordered hl ho) pairs
  obtain ⟨eq,es⟩ := hu'.2.2.2.2.2 h le_rfl (rel l v) ⟨hf.1,hf.2.1,hf.2.2 _ le_rfl⟩
  refine ⟨w,Z,hw,?_,?_⟩
  · filter_upwards [eq,e h le_rfl] with ω hω ea
    filter_upwards [hω,ea.2] with p ep eo
    rw [← ep]
    exact eo
  intro s hs
  filter_upwards [es s hs _ (hr s hs),e s hs] with ω eq' eo
  rw [← eq']
  exact eo.1

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.table_segment
