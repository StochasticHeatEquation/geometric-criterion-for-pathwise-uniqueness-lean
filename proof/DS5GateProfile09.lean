import DS5TrialRun
import Unified.DotTakeover.Zoom.Screen
import Unified.DotTakeover.Zoom.RealShort
import Unified.DotTakeover.Zoom.Final
import DS5GateBound09

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16
open Unified.Local16.Strong (Fixed State)
open Unified.Local17.Physical (powerIndex focus)
open Unified.DotTakeover.Zoom (flag supProfile initial initial_meas adapted
  final_interval_profile profile_threshold short_actual box_iff exceeds profile)
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Gate09
set_option maxHeartbeats 2000000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Q H a K A h α γ q b C L d R e T : ℝ}
    {p : Trial P F Q H a K A h} {X : Paths.Process Ω} {N : ℕ}

/-- Precisely the last conclusion of rectangle_weights_literal, on the
    given physical path and at the pre-edit time. -/
def Screen (p : Trial P F Q H a K A h) (X : Paths.Process Ω)
    (k L b C : ℝ) (N : ℕ) : Prop :=
  ∀ᵐ z ∂P, 0 < p.w z →
    let V := X (p.t - h.toNNReal) z
    RectangleScreen.zoom h k p.x V ∈ RectangleScreen.box L ∧ ∀ i ≤ N,
      (b^i)^(-k) * Localized.heat V (127*b^i+h) p.x ≤ C

theorem physical_start {k : ℝ} (screen : Screen p X k L b C N) :
    ∀ᵐ z ∂P, 0 < p.w z →
      focus h k p.x (X (p.t-h.toNNReal) z) ∈ Local18.box L := by
  filter_upwards [screen] with z hz hw
  exact (box_iff (focus h k p.x (X (p.t-h.toNNReal) z)) L).mp (hz hw).1

/-- The time-one profile loss is incurred on the original lower path.
    The constants are chosen before the resolution and the physical law. -/
def Last (α γ b C T p₀ : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {D : ClockRoot.Driver P F α} {μ : State} {X : Paths.Process Ω} {v : Paths.Field Ω}
      (reg : Fixed α), SchemePath D reg.scheme γ μ X v →
      ∀ s x : ℝ, 0 ≤ s →
      let E := {z | T < supProfile (X (s+b^N).toNNReal z) (b^N) (powerIndex α γ) x}
      MeasurableSet[F (s+b^N).toNNReal] E ∧
      ∀ᵐ z ∂P.restrict (initial X b (powerIndex α γ) s x C N),
        P[flag E | F s.toNNReal] z ≤ p₀/2

theorem choose_last {p₀ : ℝ} (ad : RootAux.Admissible α γ) (hj : α*γ < q)
    (hq : q < α) (hb : 0 < b) (hb' : b < 1) (hc : 0 < C) (hp : 0 < p₀) :
    ∃ T : ℝ, 1 ≤ T ∧ Last.{u} α γ b C T p₀ := by
  obtain ⟨M,hM,clock⟩ := short_actual.{u} ad hj hq
  obtain ⟨C',hc',law⟩ := final_interval_profile ad hj hq hb hb' hc hM clock
  have qp : 0 < q := (mul_pos (zero_lt_one.trans ad.lower) ad.pos).trans hj
  obtain ⟨T,hT,cost⟩ := profile_threshold hc' hp qp
  refine ⟨T,hT,?_⟩
  intro N hn Ω m P pr F rc fc D μ X v reg sol s x hs
  obtain ⟨me,bound⟩ := law N hn reg sol s x hs T hT
  exact ⟨me,bound.mono fun _ h => h.trans cost⟩

def bad (p : Trial P F Q H a K A h) (X : Paths.Process Ω) (k T : ℝ) :=
  {z | T < supProfile (X p.t z) h k p.x}

theorem at_trial [F.IsRightContinuous] [F.IsComplete P]
    {D : ClockRoot.Driver P F α} {μ : State} {v : Paths.Field Ω} {reg : Fixed α}
    {p₀ : ℝ} (last : Last.{u} α γ b C T p₀)
    (hb : 0 < b) (hb' : b < 1) (hn : 1 ≤ N) (hh : h = b^N)
    (sol : SchemePath D reg.scheme γ μ X v)
    (screen : Screen p X (powerIndex α γ) L b C N) :
    MeasurableSet (bad p X (powerIndex α γ) T) ∧
    ∀ᵐ z ∂P, 0 < p.w z →
      P[flag (bad p X (powerIndex α γ) T) | F (p.t-h.toNNReal)] z ≤ p₀/2 := by
  let s := p.t - h.toNNReal
  have hp : 0 < h := hh.symm ▸ pow_pos hb N
  have hu : h ≤ 1 := hh.trans_le (pow_le_one₀ hb.le hb'.le)
  have hl : h.toNNReal ≤ p.t := Real.toNNReal_le_iff_le_coe.mpr (by linarith [p.tx.1])
  have he : ((s:ℝ) + b^N).toNNReal = p.t := by
    unfold s
    rw [NNReal.coe_sub hl, Real.coe_toNNReal _ hp.le, ← hh, sub_add_cancel, Real.toNNReal_coe]
  have row := last N hn reg sol (s:ℝ) p.x s.coe_nonneg
  dsimp only at row
  rw [he, Real.toNNReal_coe] at row
  have event : {z | T < supProfile (X p.t z) (b^N) (powerIndex α γ) p.x} =
      bad p X (powerIndex α γ) T := by
    unfold bad
    rw [← hh]
  rw [event] at row
  refine ⟨F.le _ _ row.1,?_⟩
  have mi := initial_meas (adapted sol) hb (powerIndex α γ) (s:ℝ) p.x C N
  have on := (ae_restrict_iff' (F.le _ _ mi)).mp row.2
  filter_upwards [screen,on] with z hscreen hz active
  apply hz
  change ∀ i ≤ N, (b^i)^(-powerIndex α γ) *
      HeatStart.evolve (X (s:ℝ).toNNReal z) (127*b^i+b^N) p.x ≤ C
  rw [Real.toNNReal_coe, ← hh]
  exact (hscreen active).2

#print axioms physical_start
#print axioms choose_last
#print axioms at_trial
end DS5.Gate09
