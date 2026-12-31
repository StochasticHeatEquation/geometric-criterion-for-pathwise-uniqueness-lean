import STV8DriverRow

/-! Compose real R24 gate selection with the R16 consumer at every
original eligible grid label. The marked ticket and the actual
forward killed evolution are the two remaining producer inputs. -/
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


theorem rows_of_tickets
    (sol : MarkedPath (driver j) reg.scheme γ μ X x) (hA : 0 ≤ A)
    (E : DS5.RealRows.Eligible (DS5.Config.F j) X weight k β L d C N)
    (hit : ∀ i : labels (s J),
      let u := seed (probLaw j) q H K hA E (s_pos J) i
      ∃ (δ : Sample j → State) (B : ℝ),
        Measurable[DS5.Config.F j u.t] δ ∧
        Ticket u X (editOf u he) δ (.marked (driver j)) k b B p₀)
    (kill : ∀ i : labels (s J),
      let u := seed (probLaw j) q H K hA E (s_pos J) i
      ∀ (δ : Sample j → State) (B : ℝ) (S : Set (Sample j)),
        Measurable[DS5.Config.F j u.t] δ → Gate u he X δ S k b B p₀ →
        ∃ tail, Evolution (originOf u δ S tail hk small) he X S) :
    ∃ g : Family j q H (k+1/2) K A J weight hq hk C ε he,
      g.actual.linked X k b p₀ := by
  let u := seed (probLaw j) q H K hA E (s_pos J)
  have one (i : labels (s J)) :
      ∃ p : Origin (Sample j) K q J, ∃ z : Positive X p he (k+1/2) A k b p₀,
        (p.t:ℝ) = i.val.1 ∧ p.x = i.val.2 ∧ z.w =ᵐ[probLaw j] byLabel (s_pos J) weight i ∧
        PhysicalTests (driver j) p.t p.ball p.test := by
    obtain ⟨δ,B,md,ticket⟩ := hit i
    obtain ⟨S,g⟩ := take_gate small ticket
    obtain ⟨tail,e⟩ := kill i δ B S md g
    have eq := seed_site (q:=q) (H:=H) (K:=K) E i hA
    exact ⟨originOf (u i) δ S tail hk small,g.positive sol e,eq.1,eq.2.1,
      EventuallyEq.rfl,e.src⟩
  choose site row time centre pay src using one
  exact ⟨realized site row sol hA time centre pay src,realized_linked site row sol hA time centre pay src⟩

theorem scale_of_tickets (ad : RootAux.Admissible j.val γ)
    (clk : d^N = s J) (small : s J ≤ 1/8) (room : Room reg ξ radius)
    (hA : 0 ≤ A)
    (hit : ∀ (X : Paths.Process (Sample j)) (x : Paths.Field (Sample j)),
      MarkedPath (driver j) reg.scheme γ μ X x →
      ∀ (w : Label (s J) → Sample j → ℝ)
        (E : DS5.RealRows.Eligible (DS5.Config.F j) X w (growthHeightExponent j.val γ) β L d C N)
        (i : labels (s J)),
      let u := seed (probLaw j) q H K hA E (s_pos J) i
      ∃ (δ : Sample j → State) (B : ℝ),
        Measurable[DS5.Config.F j u.t] δ ∧
        Ticket u X (editOf u he) δ (.marked (driver j)) (growthHeightExponent j.val γ) b B p₀)
    (kill : ∀ (X : Paths.Process (Sample j)) (x : Paths.Field (Sample j)),
      MarkedPath (driver j) reg.scheme γ μ X x →
      ∀ (w : Label (s J) → Sample j → ℝ)
        (E : DS5.RealRows.Eligible (DS5.Config.F j) X w (growthHeightExponent j.val γ) β L d C N)
        (i : labels (s J)),
      let u := seed (probLaw j) q H K hA E (s_pos J) i
      ∀ (δ : Sample j → State) (B : ℝ) (S : Set (Sample j)),
        Measurable[DS5.Config.F j u.t] δ →
        Gate u he X δ S (growthHeightExponent j.val γ) b B p₀ →
        ∃ tail, Evolution (originOf u δ S tail hk small) he X S) :
    MarkedScale.{0} j γ μ q H β K A L d C b p₀ (1+ε) hq hk 1 N J ξ radius := by
  apply original_scale (he:=he) ad clk small room
  intro Y v sol w E
  exact rows_of_tickets sol hA E (hit Y v sol w E) (kill Y v sol w E)

end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.rows_of_tickets
#print axioms DS5.RealRows.Sign.scale_of_tickets

