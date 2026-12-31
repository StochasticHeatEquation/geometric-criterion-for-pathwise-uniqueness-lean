import L43L17.WhiteHead
import L43L17.Pull25
import L43L17.StableEvolution
import L43L17.WhiteEvolution
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Stable SheTheorem Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Same43
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a q H K C c h : ℝ} {α : Index}
    {s v : ℝ≥0} {I : ℝ≥0 → Ω → ℝ}

open Unified.Theory07.Killing Unified.Theory10 Unified.Theory10.Window
open Unified.Theory11 Unified.Theory11.Restart43
open Unified.DotTakeover.L44
open SHEUnified.R2
open RegularizedBounds (mass)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {j : ℕ} {p : Origin Ω K q j}
    {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ} {u b d : ℝ≥0 → Ω → ℝ → ℝ}
    {steps : List Stage} {E : SegmentLaw Ω} {B : GlobalLaw Ω} {R : Noise45 Ω}
    [F.IsComplete P]


open Unified.DotTakeover Unified.Theory11.BandClosure FiniteTable
open Unified.Theory11.White43
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
variable [F.IsRightContinuous] {L : ℝ} {U : Set ℝ}



open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open Unified.Local16.Strong
open Unified.Couple.Lip
open SHEUnified.Group19.Killed (Transport Right FixedPull)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (MarkedPath WhitePath)
open Unified.Theory07.Killing (s_pos)
open DS5.Gate09
set_option maxHeartbeats 3000000
variable {γ : ℝ} {μ : FiniteMeasure ℝ} {T : ℝ≥0}
  {U₀ U₁ : Paths.Field Ω} {Z : Paths.Process Ω} {S : Set Ω} {θ : Ω → Ω}

open Unified.Theory07.Killing (s_pos)
open Group17.StableArray (futureArray)
open scoped Classical
variable {reg : Fixed 2} {W : WhiteNoise P F} {l : ℝ≥0} {A₀ : ℝ}
theorem white_site (sol : WhitePath W reg.scheme γ μ Z U₀)
    (p : Origin Ω K q j) (hq : 2 < q)
    (e : Edit P F p.t (futureWhite W p.t) S θ)
    (causal : ∀ r, Measurable[F r,F r] θ)
    (hd : Measurable[F p.t] p.δ)
    (hδ : ∀ᵐ z ∂P, ((p.δ z).mass : ℝ) ≤ A₀ * (Unified.Theory07.Killing.s j)^a)
    (eq : ∀ᵐ z ∂P.restrict S, Z p.t (θ z) = Z p.t z + p.δ z)
    (w : Ω → ℝ) (wm : Measurable[F (p.t - (Unified.Theory07.Killing.s j).toNNReal)] w)
    (wb : ∀ᵐ z ∂P, 0 ≤ w z ∧ w z ≤ (Unified.Theory07.Killing.s j)^a)
    (H : ℝ)
    (hm : white_mild W reg γ Z U₀ p S θ) :
    ∃ X, ∃ z : Stopped P F (roll p X) H a A₀, ∃ V : Versions P F (roll p X),
    let t := version_trial V z
    t.w = w ∧ t.cut = S ∧
    (∀ᵐ y ∂P, ∀ r ≤ 2-p.t, t.M (r+p.t) y = gapAt S Z p.t θ id r y) ∧
    (∀ r ∈ Icc p.t 2, (roll p X).mass r ≤ᵐ[P] gapAt S Z p.t θ id (r-p.t)) ∧
    (∀ r ∈ Icc p.t 2, Measurable[F r] (fun y => ((roll p X).ν r y).toMeasure)) ∧
    (∀ v ∈ Icc p.t 2, LocalOn P F p.t v ((roll p X).test v)) ∧
    Right P p.t 2 t.mass ∧ t.KilledAt PathR ∧
    DS5.Cut.StartReading t p.δ coord Wiener j ∧
    (∀ D₀ c C : ℝ, ∀ me : MeasurableSet (t.success c C),
      FarPair.OnWalsh (t.label D₀ hq p.hk (s_pos j) me) W) := by
  have hn := (one_div_pos.mpr (show (0:ℝ) < 2 by norm_num)).le.trans sol.range.1
  have pred := sol.data.predictable
  have h₀ := post_predictable (θ:=id) e.cut (fun _ => measurable_id) pred
  have h₁ := post_predictable e.cut causal pred
  have mult := coeff_multiplier reg hn sol.range.2.le h₀ h₁
  obtain ⟨steps,u,b,X,Y,free,state,g,k⟩ := killed_white W p hq hd mult.1 mult.2 mult.3
  have unique := white_law_unique mult.1 mult.2 mult.3 free hm.1 state hm.2 .rfl
  have eqb : ∀ᵐ z ∂P, ∀ᵐ x ∂box (2-p.t) univ,
      b x.1 z x.2 = change S θ p.t U₀ x.1 z x.2 := by
    filter_upwards [unique.1] with z hz
    filter_upwards [hz] with x h
    simpa only [onD,spatialDomain,indicator_of_mem (mem_univ x.2)] using! h
  have root := white_root sol e.cut e.move
    (g.fields.mono fun _ h => h.mono fun _ hx => hx.1.trans hx.2) eqb
  obtain ⟨J,hJ⟩ := k (exit_integrable hd hδ) root
  obtain ⟨V,_⟩ := versions g hJ.law
  let z := actual_stopped (H:=H) g hJ hd hδ w wm wb S e.cut
  have ord := white_order sol e p.δ eq
  have same := same_gap ord (F.le _ _ e.cut) e.move sol.data.cadlag unique.2
    hJ.above.version (hJ.above.simultaneous.mono fun _ hz => hz.1)
  have q' := reading_actual V z
  refine ⟨X,z,V,rfl,rfl,?_,?_,z.adapted,z.localTest,q'.2.2.1,q'.1,q'.2.1,?_⟩
  · filter_upwards [same] with y hy r hr
    change freePath45 p.δ J (r+p.t-p.t) y = _
    rw [add_tsub_cancel_right]
    exact hy r hr
  · intro r hr
    filter_upwards [z.dom r hr,same] with y hy hs
    exact hy.trans_eq (hs _ (tsub_le_tsub_right hr.2 _))
  · exact fun D₀ _ _ me => on_white g V z W hJ.law D₀ hq me

end DS5.RealRows.Same43
