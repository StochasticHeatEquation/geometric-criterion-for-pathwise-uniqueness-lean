import Rows43.Charge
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

open scoped RealInnerProductSpace Unified.Conv
open Unified.Local16 (SchemePath)

theorem same_noise45 {H H' : ℝ≥0 → Ω → ℝ → ℝ}
    (h : stable45 D H I) (pr : PredictableField F H')
    (eq : ∀ᵐ z ∂P, ∀ᵐ p ∂timeSpace, H p.1 z p.2 = H' p.1 z p.2)
    :
    stable45 D H' I := by
  have hp : MarkedPredictable F (Local16.driver (fun z t y => H' t z y)) := by
    change MarkedPredictable F (FarPair.mark (baseMark H'))
    exact mark_pred pr
  have hg : Compensated D (Local16.driver (fun z t y => H t z y)) I := h
  apply hg.congr_field hp
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hg.predictable.measurable
    hp.measurable)).mpr ?_
  filter_upwards [eq] with z hz
  unfold intensity
  refine (Measure.ae_prod_iff_ae_ae (measurable_prodMk_left
    (measurableSet_eq_fun hg.predictable.measurable hp.measurable))).mpr ?_
  unfold timeSpace at hz
  filter_upwards [Measure.ae_ae_of_ae_prod hz] with t ht
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
    (ν := marks α)).ae ht] with p h
  change H t z p.1 * _ = H' t z p.1 * _
  rw [h]

theorem charge_link {δ : Ω → FiniteMeasure ℝ} {M : ℝ≥0 → Ω → ℝ}
    (h : StableEvolution D none T d u δ .empty Y)
    (charge : stable45 D (coef45 d b) I)
    (pay : ∀ᵐ z ∂P, ∀ r, M r z = ((δ z).mass : ℝ) + (I r z - I 0 z))
    (pd : PredictableField F d) (pb : PredictableField F b)
    (eq : ∀ᵐ z ∂P, ∀ᵐ p ∂box T univ, u p.1 z p.2 = b p.1 z p.2) :
    ∀ r ≤ T, M r =ᵐ[P] mass Y r := by
  intro r hr
  obtain ⟨J,hj,hm⟩ := free_stable45 h r hr
  have pr : PredictableField F (freeTest45 r d b) := pred45 pd pb measurable_const r
  have hj' : stable45 D (freeTest45 r d b) J := by
    apply same_noise45 hj pr
    filter_upwards [eq] with z hz
    have hz' := (ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).mp hz
    filter_upwards [hz'] with p hp
    by_cases e : p.1 ∈ Ioc (0:ℝ≥0) r
    · have t := hp ⟨⟨e.1,e.2.trans hr⟩,trivial⟩
      simp [freeTest45,integrand45,e,t]
    simp [freeTest45,integrand45,e]
  have he := stable_local45 D (show 0 ≤ r from bot_le) charge hj'
    (fun t z y => by simp [freeTest45,integrand45,coef45])
  filter_upwards [pay,he,hm] with z hp he hm
  rw [hm,he,hp]

end DS5.RealRows.Same43