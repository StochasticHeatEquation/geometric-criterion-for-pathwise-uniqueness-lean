import STV8Driver
import Rows43.CutSolution

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Sign
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 900
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
open DS5.Config (Sample probLaw driver)
open DS5.Push (upper lower image cell times spaces bandAt)
open Group17.StableArray (futureArray)
open SHEClosed.Actual.Tight.Series (MarkedPath)
open DS5.Gate09 (selected seed ratio25_multiplier ratio25_nonneg)
open SHEUnified.PairFive (labels)
open RectangleScreen (Label)
open Unified.Local16
open Unified.Theory10 Unified.Theory10.Window Unified.DotTakeover.L44
open SHEUnified.PairFive.Separate.Absolute (graph)
open DS5.RealRows.Sign.Elapsed (atCut future)
open SHEUnified.R2
open Unified.Stable (MarkedPRM)
open Unified.Theory11 Unified.Theory11.Restart43
open Unified.DotTakeover Unified.Theory11.BandClosure FiniteTable
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open DS5.RealRows.Same43 (actualGap post_predictable multiplier change ratio_root gap_mass restart_order)
variable {j : Stable.Index} {γ C p₀ H a A K q k b ε : ℝ} {he : 0 < ε} {J : ℕ}
    {X : Paths.Process (Sample j)} {x : Paths.Field (Sample j)}
    {μ : State} {reg : Fixed j.val}
    {base : Trial (probLaw j) (DS5.Config.F j) q H a K A (s J)}
    {δ : Sample j → State} {S : Set (Sample j)}
variable {β L d : ℝ} {N : ℕ} {hA : 0 ≤ A}

theorem Gate.edit43 (g : Gate base he X δ S k b 0 p₀) (small : s J ≤ 1/8) :
    Edit (probLaw j) (DS5.Config.F j) base.t (futureArray (driver j) base.t) S (editOf base he) := by
  let B := cell j base.t base.x ε (s J) (s_pos J)
  have box : B.carrier = times base.t (s J) ×ˢ
      (spaces base.x (s J) ×ˢ bandAt ε ((s J) ^ (3/(2*j.val)))) := rfl
  have hd : 0 < (s J) ^ (3/(2*j.val)) := Real.rpow_pos_of_pos (s_pos J) _
  have before : ∃ r : ℝ≥0, r < base.t ∧ ∀ p ∈ B.carrier, p.1 ≤ r := by
    refine ⟨((base.t:ℝ)-s J+s J/2).toNNReal,?_,?_⟩
    · apply NNReal.coe_lt_coe.mp
      rw [Real.coe_toNNReal _ (by linarith [base.tx.1])]
      linarith [s_pos J]
    intro p hp
    exact NNReal.coe_le_coe.mp (le_trans
      (show (p.1:ℝ) ≤ (base.t:ℝ)-s J+s J/2 from hp.1.2) (Real.le_coe_toNNReal _))
  exact (DS5.Push.stable_swap box he hd before g.mc g.inside).1.forward

/-- The physical realization on the original L56 dyadic graph. -/
theorem Gate.positive43 (g : Gate base he X δ S k b 0 p₀)
    (hq : 2 < q) (hk : 0 < K) (small : s J ≤ 1/8)
    (hA : 0 ≤ A) (md : Measurable[DS5.Config.F j base.t] δ)
    (sol : MarkedPath (driver j) reg.scheme γ μ X x) :
    Nonempty (PositivePath base he X δ S) := by
  obtain ⟨hy,hx,lower,init,fin,steps,hplan,_⟩ := g.prepare hq hk small hA md
  have e := g.edit43 small
  have causal := (chart j base.t base.x he (s_pos J) base.tx.1 small g.mc g.inside).forward
  have hn := (one_div_pos.mpr (zero_lt_one.trans j.property.1)).le.trans sol.range.1
  have pred := sol.data.predictable
  have h₀ := post_predictable (θ:=id) e.cut (fun _ => measurable_id) pred
  have h₁ := post_predictable e.cut causal pred
  have mult := ratio25_multiplier (i:=j) reg hn sol.range.2.le h₀ h₁
  let c := multiplier reg γ S (editOf base he) base.t x
  have bound : ∀ᵐ z ∂probLaw j, ∀ᵐ p ∂box (2-base.t) univ,
      0 ≤ c p.1 z p.2 ∧ c p.1 z p.2 ≤ reg.lip γ ∧
        (p.2 ∉ reg.A → c p.1 z p.2 = 0) :=
    ae_of_all _ fun z => ae_of_all _ fun p =>
    ⟨ratio25_nonneg reg hn _ _ _, le_trans (le_abs_self _)
      (by simpa only [Real.norm_eq_abs,c,multiplier,editOf] using mult.3 p.1 z p.2),mult.4 _ _ _⟩
  let D := future (driver j) base.t
  let Z := noneInserted (atCut (DS5.Config.F j) base.t)
  have hg : InGraph (probLaw j) (2-base.t) Z (graph base.x K q J) :=
    ae_of_all _ fun _ i => Fin.elim0 i
  have ho : OrderedImpulses (probLaw j) (2-base.t) Z Z := ae_of_all _ fun _ _ _ _ => le_rfl
  obtain ⟨u,v,Y,W,r,f,_,_,_,_,law,_⟩ := linear_stable_tables D reg.interval.measurableSet
    (reg.bounded j.property.2) hplan mult.1 mult.2 bound hx hy lower init hg ho
  rw [Signed43.empty_opening] at f law
  have free := no_table D r
  have noise : ∀ z, (Shift.prm (driver j) base.t).N (editOf base he z) =
      (Shift.prm (driver j) base.t).N z :=
    (Same43.original_future j base.t base.x he (s_pos J)).1
  have heq : ∀ᵐ z ∂(probLaw j).restrict S, X base.t (editOf base he z) =
      X base.t z + δ z := by
    filter_upwards [ae_restrict_of_ae g.sel,ae_restrict_mem ((DS5.Config.F j).le _ _ g.mc)]
      with z hz hs
    exact (hz hs).1.2.1
  obtain ⟨root,link,_⟩ := Same43.physical_free sol e.cut e.move causal noise δ heq free
  obtain ⟨cal,check,_⟩ := id (law (Signed43.empty_load _) fin root)
  obtain ⟨I,above⟩ := stable_dom45 free check.regular f.measures f.fields root
  exact ⟨⟨steps,cal,c,u,v,Y,W,I,check,above,link⟩⟩

theorem positive_runs43 (j : Stable.Index) (μ : State) (γ : ℝ) (reg : Fixed j.val)
    (q H β K A L d C b p₀ : ℝ) (he : 0 < ε) (N J : ℕ) (hA : 0 ≤ A)
    (hq : 2 < q) (hk : 0 < K) (small : s J ≤ 1/8) :
    PositiveRuns j μ γ reg q H β K A L d C b p₀ he N J hA := by
  intro X x sol w E i u₀ δ S md gate
  exact gate.positive43 hq hk small hA md sol

end DS5.RealRows.Sign
