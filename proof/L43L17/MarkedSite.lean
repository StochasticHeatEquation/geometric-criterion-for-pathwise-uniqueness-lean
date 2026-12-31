import L43L17.Meet
import L43L17.Inverse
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
variable {reg : Fixed α.val} {D : MarkedPRM α P F} {l : ℝ≥0} {A₀ : ℝ}

def physical_mild (D : MarkedPRM α P F) (reg : Fixed α.val) (γ : ℝ)
    (Z : Paths.Process Ω) (U₀ : Paths.Field Ω) (p : Origin Ω K q j)
    (S : Set Ω) (θ : Ω → Ω) : Prop :=
  MildOnly (Shift.prm D p.t) none (2-p.t)
    (multiplier reg γ S θ p.t U₀) (change S θ p.t U₀) p.δ .empty (actualGap S Z p.t θ)

theorem marked_site (sol : MarkedPath D reg.scheme γ μ Z U₀)
    (p : Origin Ω K q j) (hq : 2 < q)
    (e : Edit P F p.t (futureArray D p.t) S θ)
    (causal : ∀ r, Measurable[F r,F r] θ)
    (hd : Measurable[F p.t] p.δ)
    (hδ : ∀ᵐ z ∂P, ((p.δ z).mass : ℝ) ≤ A₀ * (Unified.Theory07.Killing.s j)^a)
    (eq : ∀ᵐ z ∂P.restrict S, Z p.t (θ z) = Z p.t z + p.δ z)
    (w : Ω → ℝ) (wm : Measurable[F (p.t - (Unified.Theory07.Killing.s j).toNNReal)] w)
    (wb : ∀ᵐ z ∂P, 0 ≤ w z ∧ w z ≤ (Unified.Theory07.Killing.s j)^a)
    (H : ℝ)
    (hm : physical_mild D reg γ Z U₀ p S θ) :
    ∃ X, ∃ z : Stopped P F (roll p X) H a A₀, ∃ V : Versions P F (roll p X),
    let t := version_trial V z
    t.w = w ∧ t.cut = S ∧
    (∀ᵐ y ∂P, ∀ r ≤ 2-p.t, t.M (r+p.t) y = gapAt S Z p.t θ id r y) ∧
    (∀ r ∈ Icc p.t 2, (roll p X).mass r ≤ᵐ[P] gapAt S Z p.t θ id (r-p.t)) ∧
    (∀ r ∈ Icc p.t 2, Measurable[F r] (fun y => ((roll p X).ν r y).toMeasure)) ∧
    (∀ v ∈ Icc p.t 2, LocalOn P F p.t v ((roll p X).test v)) ∧
    Right P p.t 2 t.mass ∧ t.KilledAt PathR ∧
    DS5.Cut.StartReading t p.δ coord Wiener j ∧
    InverseDriver D (roll p X) V ∧
    (∀ D₀ c C : ℝ, ∀ me : MeasurableSet (t.success c C),
      FarPair.OnStable (t.label D₀ hq p.hk (s_pos j) me) D) := by
  have hn := (one_div_pos.mpr (zero_lt_one.trans α.property.1)).le.trans sol.range.1
  have pred := sol.data.predictable
  have h₀ := post_predictable (θ:=id) e.cut (fun _ => measurable_id) pred
  have h₁ := post_predictable e.cut causal pred
  have mult := ratio25_multiplier (i:=α) reg hn sol.range.2.le h₀ h₁
  have bound : ∀ᵐ z ∂P, ∀ᵐ x ∂box (2-p.t) univ,
      let d := multiplier reg γ S θ p.t U₀
      0 ≤ d x.1 z x.2 ∧ d x.1 z x.2 ≤ reg.lip γ ∧
        (x.2 ∉ reg.A → d x.1 z x.2 = 0) :=
    ae_of_all _ fun z => ae_of_all _ fun x =>
    ⟨ratio25_nonneg reg hn _ _ _,le_trans (le_abs_self _)
      (by simpa only [Real.norm_eq_abs,multiplier] using mult.3 x.1 z x.2),mult.4 _ _ _⟩
  obtain ⟨steps,u,b,X,Y,free,g,k⟩ := killed_stable D p hq hd reg.interval.measurableSet
    (reg.bounded α.property.2) mult.1 mult.2 bound
  have unique := mild_unique free hm .rfl
  have root := ratio_root sol e.cut e.move (free.2.2.1.mono fun _ h => h.mono fun _ hx => hx.1) unique.1
  obtain ⟨J,hJ⟩ := k (exit_integrable hd hδ) root
  obtain ⟨V,_⟩ := versions g hJ.law
  let z := actual_stopped (H:=H) g hJ hd hδ w wm wb S e.cut
  have ord := restart_order sol e p.δ eq
  have same := same_gap ord (F.le _ _ e.cut) e.move sol.data.cadlag unique.2
    hJ.above.version (hJ.above.simultaneous.mono fun _ hz => hz.1)
  have q' := reading_actual V z
  refine ⟨X,z,V,rfl,rfl,?_,?_,z.adapted,z.localTest,q'.2.2.1,q'.1,q'.2.1,inverse_driver g V D hJ.law,?_⟩
  · filter_upwards [same] with y hy r hr
    change freePath45 p.δ J (r+p.t-p.t) y = _
    rw [add_tsub_cancel_right]
    exact hy r hr
  · intro r hr
    filter_upwards [z.dom r hr,same] with y hy hs
    exact hy.trans_eq (hs _ (tsub_le_tsub_right hr.2 _))
  · exact fun D₀ _ _ me => on_marked g V z D hJ.law D₀ hq me

end DS5.RealRows.Same43
