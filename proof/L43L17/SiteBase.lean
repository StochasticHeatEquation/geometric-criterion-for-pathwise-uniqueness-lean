import L43L17.Direct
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

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem transport_event (h : Transport P S θ) {A : Ω → Prop} (hs : ∀ᵐ z ∂P, A z) :
    ∀ᵐ z ∂P.restrict S, A (θ z) := by
  obtain ⟨k,hk⟩ := h.dom
  exact ae_of_ae_map (p:=A) h.meas (ae_mono hk (Measure.ae_smul_measure hs _))

/-- The original state difference, including the zero extension off the selected cut. -/
def actualGap (S : Set Ω) (Z : Paths.Process Ω) (l : ℝ≥0) (θ : Ω → Ω) :=
  Local16.gapState (afterCut S Z l θ) (afterCut S Z l id)

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem gap_mass {l : ℝ≥0} (ord : ∀ᵐ z ∂P, ∀ r,
    (afterCut S Z l id r z).toMeasure ≤ (afterCut S Z l θ r z).toMeasure) :
    ∀ᵐ z ∂P, ∀ r, mass (actualGap S Z l θ) r z = gapAt S Z l θ id r z := by
  filter_upwards [ord] with z hz r
  change (((afterCut S Z l θ r z).toMeasure -
    (afterCut S Z l id r z).toMeasure) univ).toReal = _
  rw [Measure.sub_apply MeasurableSet.univ (hz r),
    ENNReal.toReal_sub_of_le (hz r univ) (measure_ne_top _ _)]
  rfl

variable {reg : Fixed α.val} {D : MarkedPRM α P F} {l : ℝ≥0}

theorem restart_order (sol : MarkedPath D reg.scheme γ μ Z U₀)
    (e : Edit P F l (Group17.StableArray.futureArray D l) S θ)
    (δ : Ω → FiniteMeasure ℝ)
    (eq : ∀ᵐ z ∂P.restrict S, Z l (θ z) = Z l z + δ z) :
    ∀ᵐ z ∂P, ∀ r, (afterCut S Z l id r z).toMeasure ≤ (afterCut S Z l θ r z).toMeasure := by
  have ad : Local16.RootAux.Admissible α.val γ := ⟨α.property.1,α.property.2.le,sol.range.1,sol.range.2⟩
  obtain ⟨_,_,_,_,_,reader,phy⟩ := marked_family.{u} α reg ad
  refine ((phy sol l).orderedRestart reader e (unedited P _ e.cut) ?_).order
  filter_upwards [eq] with z hz
  rw [hz,id_eq]
  change (Z l z).toMeasure ≤ (Z l z).toMeasure + (δ z).toMeasure
  intro B
  rw [add_apply]
  exact le_self_add

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem gap_right {l : ℝ≥0} (hs : MeasurableSet S) (h : Transport P S θ)
    (hc : ∀ᵐ z ∂P, IsCadlag (fun r => Z r z)) :
    Right P 0 T (gapAt S Z l θ id) := by
  have ct : Continuous (fun x : FiniteMeasure ℝ => total x) := by
    simp_rw [← DS5.Cut.total_mass]
    exact NNReal.continuous_coe.comp FiniteMeasure.continuous_mass
  filter_upwards [hc,(ae_restrict_iff' hs).mp (transport_event h hc)] with z hz he t ht
  by_cases k : z ∈ S
  · have h1 : Continuous (fun r : ℝ≥0 => l+r) := continuous_const.add continuous_id
    have map : MapsTo (fun r => l+r) (Icc 0 T ∩ Ioi t) (Ioi (l+t)) :=
      fun r hx => add_lt_add_right (show t < r from hx.2) l
    have main {w : Ω} (hw : IsCadlag (fun r => Z r w)) :
        ContinuousWithinAt (fun r => total (Z (l+r) w)) (Icc 0 T ∩ Ioi t) t :=
      ct.continuousAt.comp_continuousWithinAt
        ((hw.isRightContinuous (l+t)).comp (f:=fun r => l+r) (x:=t)
          h1.continuousWithinAt map)
    simpa only [gapAt,SHEUnified.PairFive.Restart.afterCut,indicator_of_mem k,id_eq,Pi.sub_def] using
      (main (he k)).sub (main hz)
  · simp only [gapAt,SHEUnified.PairFive.Restart.afterCut,indicator_of_notMem k,sub_self]
    exact continuousWithinAt_const

end DS5.RealRows.Same43
