import L43.TableLoad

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
theorem table_absolute (hl : z.last ≤ T)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    {w : Field Ω} {Z : State Ω}
    (hz : tableLaw D c I z (X z.cut) w Z)
    (hp : PredictableField F (appendAt z.cut u w))
    (hs : Square P z.last univ (appendAt z.cut u w)) :
    withLoad D c (tableLoad I) z (appendAt z.cut u w) (appendAt z.cut X Z) := by
  refine absolute_forced D hu hb (X := X) (Z := Z) (O := z.domain) (E := tableLoad I z)
    (l := z.cut) (h := z.length) hl pc hL hbound hp hs ?_
  intro s _ he φ hm B hB
  have e := (hz.2.2.2.2.1 s he).1 φ hm B hB
  have he' : tableLoad I z (z.cut+s) φ = impulseRead s (FiniteTable.window z.cut z.length I)
      (impulseTest ((openInterval z.domain).test Wiener s φ)) :=
    funext fun ω => killed_after _ _ he I ω φ
  simp only [he']
  exact e

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.table_absolute
