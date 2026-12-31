import STV8DriverRun
import STV8DriverWhite

/-! R25 supplies the entire marked front before any killed realization
is requested. PositiveRuns names only the outstanding forward L43 data,
at the actual configuration, coefficient, start, label and cut. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.Group19.Killed (Right FixedPull)
open DS5.Success.V8 (pullMass transported_edits)
open Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Sign
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H a A h K q k b ε : ℝ} {J : ℕ}
    {t r v : ℝ≥0} {S D : Set Ω} {θ η : Ω → Ω} {Z : ℝ≥0 → Ω → ℝ}
open DS5.Config (Sample probLaw driver)
open DS5.Push (upper lower image cell times spaces bandAt)
open Group17.StableArray (futureArray)
open SHEClosed.Actual.Tight.Series (MarkedPath)
open DS5.Gate09 (selected)
variable {j : Stable.Index} {γ C p₀ : ℝ} {he : 0 < ε}
    {p : Origin (Sample j) K q J}
    {W : Sample j → ℝ} {X : Paths.Process (Sample j)} {x : Paths.Field (Sample j)}
    {μ : State}

variable {reg : Fixed j.val}


open DS5.Gate09 (Ticket seed)
open DS5.Grid DS5.Detection
open SHEUnified.PairFive (labels)
open RectangleScreen (Label)
variable {hq : 2 < q} {hk : 0 < K} {small : s J ≤ 1/8}
    {base : Trial (probLaw j) (DS5.Config.F j) q H a K A (s J)}
    {δ : Sample j → State} {S : Set (Sample j)} {B : ℝ}
    {tail : ℝ≥0 → Sample j → State}

open Unified.Local16
variable {β L d ξ radius : ℝ} {N : ℕ} {hA : 0 ≤ A}
    {weight : Label (s J) → Sample j → ℝ}

set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 900


def PositiveRuns (j : Stable.Index) (μ : State) (γ : ℝ) (reg : Fixed j.val)
    (q H β K A L d C b p₀ : ℝ) (he : 0 < ε) (N J : ℕ) (hA : 0 ≤ A) : Prop :=
  ∀ (X : Paths.Process (Sample j)) (x : Paths.Field (Sample j)),
    MarkedPath (driver j) reg.scheme γ μ X x →
    ∀ (w : Label (s J) → Sample j → ℝ)
      (E : DS5.RealRows.Eligible (DS5.Config.F j) X w (growthHeightExponent j.val γ) β L d C N)
      (i : labels (s J)),
    let u₀ := seed (probLaw j) q H K hA E (s_pos J) i
    ∀ (δ : Sample j → State) (S : Set (Sample j)),
      Measurable[DS5.Config.F j u₀.t] δ →
      Gate u₀ he X δ S (growthHeightExponent j.val γ) b 0 p₀ →
      Nonempty (PositivePath u₀ he X δ S)

theorem marked_at (ad : RootAux.Admissible j.val γ)
    (clk : d^N = s J) (small : s J ≤ 1/8) (room : Room reg ξ radius)
    (hA : 0 ≤ A)
    (front : ∀ {X : Paths.Process (Sample j)} {x : Paths.Field (Sample j)},
      MarkedPath (driver j) reg.scheme γ μ X x →
      ∀ {w : Label (s J) → Sample j → ℝ}
        (E : DS5.RealRows.Eligible (DS5.Config.F j) X w (growthHeightExponent j.val γ) β L d C N),
      ∃ (δ : labels (s J) → Sample j → State) (cut : labels (s J) → Set (Sample j)),
        ∀ i : labels (s J),
        let u₀ := seed (probLaw j) q H K hA E (s_pos J) i
        Measurable[DS5.Config.F j u₀.t] (δ i) ∧
          Gate u₀ he X (δ i) (cut i) (growthHeightExponent j.val γ) b 0 p₀)
    (run : PositiveRuns j μ γ reg q H β K A L d C b p₀ he N J hA) :
    MarkedScale.{0} j γ μ q H β K A L d C b p₀ (1+ε) hq hk 1 N J ξ radius := by
  apply physical_scale (he:=he) ad (clk.symm ▸ s_pos J) (clk.symm ▸ small)
  refine ⟨reg,room,?_⟩
  intro Y y sol
  rw [clk]
  intro w E
  obtain ⟨δ,S,g⟩ := front sol E
  let z (i : labels (s J)) : Site (seed (probLaw j) q H K hA E (s_pos J) i) he Y
      (growthHeightExponent j.val γ) b p₀ hk small :=
    ⟨δ i,S i,(g i).1,(g i).2,Classical.choice (run Y y sol w E i (δ i) (S i) (g i).1 (g i).2)⟩
  exact ⟨s_pos J,table sol hA E z,table_linked sol hA E z⟩

theorem physical_marked (j : Stable.Index) (μ : State) (hL : 0 < L)
    (hγ : 1/(j.val:ℝ) ≤ γ) (hγ' : γ < 1) {I : ℕ} (hi : 3 ≤ I) (hc : 0 < C) :
    ∃ ε b A₀ p₀ : ℝ, ∃ he : 0 < ε, ∃ h₀ : 0 < A₀, ε < 1 ∧ 0 < b ∧ 0 < p₀ ∧
      ∀ N : ℕ, 1 ≤ N → ∀ ξ R : ℝ, 0 < ξ → 0 < R →
        s (I*N) = (s I)^N ∧ s (I*N) ≤ 1/8 ∧
        ∃ reg : Fixed j.val, Room reg ξ R ∧
        (∃ X u, MarkedPath (driver j) reg.scheme γ μ X u) ∧
        ∀ {q H β K A : ℝ} (hq : 2 < q) (hk : 0 < K) (cap : A₀ ≤ A),
          PositiveRuns j μ γ reg q H β K A L (s I) C b p₀ he N (I*N) (h₀.le.trans cap) →
          MarkedScale.{0} j γ μ q H β K A L (s I) C b p₀ (1+ε) hq hk 1 N (I*N) ξ R := by
  obtain ⟨ε,b,A₀,p₀,he,lt,hb,h₀,hp,go⟩ := physical_front j μ hL hγ hγ' hi hc
  refine ⟨ε,b,A₀,p₀,he,h₀,lt,hb,hp,?_⟩
  intro N hn ξ R hξ hR
  obtain ⟨power,sm,reg,room,ex,front⟩ := go N hn ξ R hξ hR
  refine ⟨power,sm,reg,room,ex,?_⟩
  intro q H β K A hq hk cap run
  have ad : RootAux.Admissible j.val γ := ⟨j.property.1,j.property.2.le,hγ,hγ'⟩
  exact marked_at ad power.symm sm room (h₀.le.trans cap)
    (by intro X x sol w E; exact front sol E (H:=H) hq hk cap _) run

end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.marked_at
#print axioms DS5.RealRows.Sign.physical_marked
