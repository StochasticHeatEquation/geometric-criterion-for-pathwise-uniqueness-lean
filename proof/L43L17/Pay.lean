import L43L17.Reading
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


def ceiling (p : Origin Ω K q j) (J : ℝ≥0 → Ω → ℝ) (r : ℝ≥0) :=
  freePath45 p.δ J (r-p.t)

omit m in
theorem knownMass {G : MeasurableSpace Ω} {ν : Ω → FiniteMeasure ℝ}
    (hν : Measurable[G] ν) : Measurable[G] (fun z => ((ν z).mass : ℝ)) :=
  NNReal.continuous_coe.measurable.comp (FiniteMeasure.continuous_mass.measurable.comp hν)

omit [F.IsComplete P] in
theorem ceiling_mart {J : ℝ≥0 → Ω → ℝ}
    (hd : Measurable[F p.t] p.δ) (hd' : Integrable (fun z => ((p.δ z).mass : ℝ)) P)
    (hJ : Martingale J (after F p.t) P) :
    Martingale (fun r : Icc p.t (2:ℝ≥0) => ceiling p J r.val) (interval F p.t 2) P := by
  have h₀ : Measurable[after F p.t 0] (fun z => ((p.δ z).mass : ℝ)) := by
    rw [after,Shift.const,add_zero]
    exact knownMass hd
  have hA : StronglyAdapted (after F p.t) (fun _ z => ((p.δ z).mass : ℝ)) :=
    fun t => (h₀.mono ((after F p.t).mono bot_le) le_rfl).stronglyMeasurable
  have hM : Martingale (fun _ z => ((p.δ z).mass : ℝ)) (after F p.t) P :=
    ⟨hA,fun {r _} _ => EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable ((after F p.t).le r) (hA r) hd')⟩
  exact back (hM.add hJ)

def stopped {J : ℝ≥0 → Ω → ℝ}
    (g : Scheduled (after F p.t) P (sealed p) steps (2-p.t) E B u b (initial p) X Y)
    (h : Signed43.MassLaw P (after F p.t) R (sealed p) steps (2-p.t) d u (initial p) X)
    (above : Domination45 P (after F p.t) R (2-p.t) d b p.δ X Y J)
    (entry : mass Y 0 =ᵐ[P] fun z => ((p.δ z).mass : ℝ))
    (hd : Measurable[F p.t] p.δ) (hd' : Integrable (fun z => ((p.δ z).mass : ℝ)) P)
    {A : ℝ} (hδ : ∀ᵐ z ∂P, ((p.δ z).mass : ℝ) ≤ A * (Unified.Theory07.Killing.s j)^a)
    (w : Ω → ℝ) (wm : Measurable[F (p.t - (Unified.Theory07.Killing.s j).toNNReal)] w)
    (wb : ∀ᵐ z ∂P, 0 ≤ w z ∧ w z ≤ (Unified.Theory07.Killing.s j)^a)
    (cut : Set Ω) (mc : MeasurableSet[F p.t] cut) :
    Stopped P F (roll p X) H a A where
  w := w
  wm := wm
  wb := wb
  cut := cut
  mc := mc
  M := ceiling p J
  mart := ceiling_mart hd hd' above.mart
  mn := by
    intro r hr
    filter_upwards [above.version _ (tsub_le_tsub_right hr.2 p.t)] with z hz
    change 0 ≤ freePath45 p.δ J (r-p.t) z
    rw [← hz]
    exact NNReal.coe_nonneg _
  exitBound := by
    filter_upwards [above.version 0 bot_le,entry,hδ] with z hz he hb
    change freePath45 p.δ J (p.t-p.t) z ≤ _
    rw [tsub_self,← hz]
    exact he.le.trans hb
  dom := by
    intro r hr
    filter_upwards [dominates g hr,above.version _ (tsub_le_tsub_right hr.2 p.t)] with z hz he
    exact hz.trans_eq he
  adapted := fun _ hr => read_adapted g hr
  localTest := fun _ hv => read_local g h hv

end DS5.RealRows.Same43
