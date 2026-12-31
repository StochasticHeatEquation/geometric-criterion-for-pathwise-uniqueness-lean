import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Unified.BiasedShift.Force

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology Unified.Theory15.AfterCut
open SHEClosed.Conditional (Scheme)
namespace Unified.BiasedShift
open Unified.Local16 ClockRoot RootAux Window05
open Unified.Theory15.AfterCut SHEG14.SharpWeighted

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
  {α γ D : ℝ} {δ r s : ℝ≥0} {c : Scheme α} {d : Driver P F α}

theorem segment_rightContinuous (hs : 0 < s) : (segment F r s).IsRightContinuous := by
  constructor
  intro i
  rw [Filtration.rightCont_eq_of_neBot_nhdsGT]
  change (⨅ j > i, F (time r s j)) ≤ F (time r s i)
  calc
    _ ≤ F.rightCont (time r s i) := by
      rw [Filtration.rightCont_eq_of_neBot_nhdsGT]
      apply le_iInf
      intro t
      apply le_iInf
      intro ht
      obtain ⟨j,rfl⟩ := covered hs (le_self_add.trans ht.le : r ≤ t)
      exact iInf₂_le j ((time_strict r hs).lt_iff_lt.mp ht)
    _ ≤ _ := Filtration.IsRightContinuous.RC (𝓕:=F) _

def jointStop (r δ : ℝ≥0) (hs : 0 < s) (c : Scheme α) (γ D : ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) (R : ℝ≥0 → Ω → ℝ → ℝ)
    (l A : ℝ) (ω : Ω) :=
  min (hit δ α (segmentAmp hs c γ D X u r δ) (ENNReal.ofReal (capLevel α γ δ l)) ω)
    (hit δ α (relativeAmp r s α R) (ENNReal.ofReal A) ω)

theorem jointStop_le (r δ : ℝ≥0) (hs : 0 < s) (c : Scheme α) (γ D : ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) (R : ℝ≥0 → Ω → ℝ → ℝ)
    (l A : ℝ) (ω : Ω) :
    jointStop r δ hs c γ D X u R l A ω ≤ δ := (min_le_left ..).trans (hit_le ω)

theorem jointStop_stop (hs : 0 < s) (hD : 0 < D)
    (hx : Adapted F X) (hu : Paths.PredictableField F.predictable u)
    {R : ℝ≥0 → Ω → ℝ → ℝ} (hR : Unified.Tail.Pred F R) (l A : ℝ) :
    IsStoppingTime (segment F r s) (fun ω => (jointStop r δ hs c γ D X u R l A ω : WithTop ℝ≥0)) := by
  letI : (segment F r s).IsRightContinuous := segment_rightContinuous hs
  have hs' := hit_stop (T:=δ) (a:=α) (m:=ENNReal.ofReal (capLevel α γ δ l))
    (segmentAmp_predictable (γ:=γ) (δ:=δ) (r:=r) hs c hD hx hu)
  have hr' := hit_stop (T:=δ) (a:=α) (m:=ENNReal.ofReal A) (relativeAmp_pred (α:=α) (r:=r) hs hR)
  simpa [jointStop, WithTop.coe_min] using hs'.min hr'

theorem jointStop_scalar_cap (r δ : ℝ≥0) (hs : 0 < s) (c : Scheme α) (γ D : ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) (R : ℝ≥0 → Ω → ℝ → ℝ)
    (l A : ℝ) (ω : Ω) :
    accrued α (segmentAmp hs c γ D X u r δ) ω (jointStop r δ hs c γ D X u R l A ω)
      ≤ ENNReal.ofReal (capLevel α γ δ l) :=
  (accrued_mono α (segmentAmp hs c γ D X u r δ) ω (min_le_left ..)).trans (cap_B ω)

theorem jointStop_relative_cap (ha : 0 < α) (hs : 0 < s) (R : ℝ≥0 → Ω → ℝ → ℝ)
    (hR : Unified.Tail.Pred F R) (l A : ℝ) (ω : Ω) :
    Unified.Tail.clock α r (time r s (jointStop r δ hs c γ D X u R l A ω)) R ω ≤ ENNReal.ofReal A :=
  relativeAmp_cap_clock ha hs hR ω _ (min_le_right ..)

def normalizedInc (X : Paths.Process Ω) (r s : ℝ≥0) (α γ D : ℝ) (v : ℝ≥0) (ω : Ω) :=
  (B X r s α γ D v ω - B X r s α γ D 0 ω) / initial X r s α γ D ω

theorem stop_event_split (h : Range α γ) (hs : 0 < s)
    (hD : 31+(δ:ℝ) ≤ D) (hD' : D ≤ 34) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hx : Adapted F X) (hu : Paths.PredictableField F.predictable u)
    {R : ℝ≥0 → Ω → ℝ → ℝ} (hR : Unified.Tail.Pred F R)
    (l A : ℝ) (hl : 0 < l) (hA : 0 < A) (ω : Ω)
    (J : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → E 0 δ)
    (hf : accrued α (segmentAmp hs c γ D X u r δ) ω δ ≠ ∞)
    (hRfin : Unified.Tail.clock α r (time r s δ) R ω ≠ ∞)
    (hRel : 1+(Unified.Tail.clock α r (time r s δ) R ω).toReal < A)
    (hread : Reads X r s δ α γ D (jointStop r δ hs c γ D X u R l A) J ω)
    (hpre : ⇑(initialTerm r hs hD α γ X ω + N (time r s δ) ω) =ᵐ[slab 0 (jointStop r δ hs c γ D X u R l A ω)] weightedField X u r s α γ D ω)
    (hbad : ∃ v ≤ δ, l < |normalizedInc X r s α γ D v ω|) :
    (∃ v ≤ δ, l < |J v ω|) ∨ l < ‖N (time r s δ) ω‖ := by
  let τ := jointStop r δ hs c γ D X u R l A
  have hτ : τ ω ≤ δ := jointStop_le r δ hs c γ D X u R l A ω
  have hrclock : accrued α (relativeAmp r s α R) ω δ < ENNReal.ofReal A := by
    rw [relativeAmp_clock (a_pos h) hs hR,← ENNReal.ofReal_toReal hRfin]
    exact ENNReal.ofReal_lt_ofReal_iff hA |>.2 (by linarith)
  have hrhit : hit δ α (relativeAmp r s α R) (ENNReal.ofReal A) ω = δ :=
    first_top (accrued_mono α (relativeAmp r s α R) ω) hrclock
  have he : τ ω = hit δ α (segmentAmp hs c γ D X u r δ) (ENNReal.ofReal (capLevel α γ δ l)) ω := by
    unfold τ jointStop
    rw [hrhit,min_eq_left (hit_le ω)]
  by_cases hτe : τ ω = δ
  · left
    obtain ⟨v,hv,hvbad⟩ := hbad
    refine ⟨v,hv,?_⟩
    have hh := hread v hv
    change normalizedInc X r s α γ D (min v (τ ω)) ω = J v ω at hh
    rw [hτe,min_eq_left hv] at hh
    rwa [← hh]
  · right
    have hτlt : τ ω < δ := lt_of_le_of_ne hτ hτe
    have hcap : accrued α (segmentAmp hs c γ D X u r δ) ω (τ ω) =
        ENNReal.ofReal (capLevel α γ δ l) := by
      rw [he]
      exact accrued_first_reaches ω (segmentAmp_predictable hs c (by linarith) hx hu) hf (he ▸ hτlt)
    exact cap_reaches_forces (c:=c) h hs hD hD' hδ hδ' hu ω hτ hl _ hpre hcap.ge

end Unified.BiasedShift
