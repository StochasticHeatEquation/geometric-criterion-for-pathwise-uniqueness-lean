import L43L17.Agreement
import L43L17.BuildPlan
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

variable (g : Scheduled (after F p.t) P (sealed p) steps (2-p.t)
    E B u b (initial p) X Y)
include g

theorem measure_eq {r : ℝ≥0} (hr : r ∈ Icc p.t 2) :
    ∀ᵐ z ∂P, ((roll p X).ν r z).toMeasure = (X (r-p.t) z).toMeasure := by
  by_cases e : r = p.t
  · subst r
    rw [tsub_self,g.starts]
    exact ae_of_all _ fun z => by simp [Origin.ν,roll,initial,Origin.ball]
  filter_upwards [g.supported _ (tsub_le_tsub_right hr.2 p.t)] with z hz
  have hs : ∀ᵐ y ∂(X (r-p.t) z).toMeasure, y ∈ p.ball r := by
    filter_upwards [hz] with y hy
    have h := sealed_sub p hy
    change y ∈ p.ball (p.t+(r-p.t)) at h
    rwa [add_tsub_cancel_of_le hr.1] at h
  unfold Origin.ν
  change ((if r = p.t then p.δ z else X (r-p.t) z).restrict (p.ball r)).toMeasure = _
  rw [ite_eq_right e,FiniteMeasure.restrict_measure_eq,Measure.restrict_eq_self_of_ae_mem hs]

theorem read_adapted {r : ℝ≥0} (hr : r ∈ Icc p.t 2) :
    Measurable[F r] (fun z => ((roll p X).ν r z).toMeasure) := by
  have ha := g.adapted (r-p.t)
  rw [after_sub F hr.1] at ha
  have hX : Measurable[F r] (fun z => (X (r-p.t) z).toMeasure) :=
    measurable_subtypeVal.comp ha
  intro S hs
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hX hs)
  filter_upwards [measure_eq g hr] with z hz
  change ((roll p X).ν r z).toMeasure ∈ S ↔ (X (r-p.t) z).toMeasure ∈ S
  rw [hz]

theorem read_mass {r : ℝ≥0} (hr : r ∈ Icc p.t 2) :
    (roll p X).mass r =ᵐ[P] mass X (r-p.t) := by
  filter_upwards [measure_eq g hr] with z hz
  unfold Origin.mass
  rw [hz]
  rfl

theorem read_test {r v : ℝ≥0} (hv : v ∈ Icc p.t 2) (hr : r ∈ Icc p.t v) :
    (roll p X).test v r =ᵐ[P] fun z =>
      ∫ y, survive45 (sealed p) (r-p.t) (v-p.t) y ∂(X (r-p.t) z).toMeasure := by
  filter_upwards [measure_eq g ⟨hr.1,hr.2.trans hv.2⟩,
    g.supported _ (tsub_le_tsub_right (hr.2.trans hv.2) p.t)] with z hz hs
  unfold Origin.test
  rw [hz]
  apply integral_congr_ae
  filter_upwards [hs] with y hy
  exact (survival p hr y).trans (same_survival hy (v-p.t)).symm

theorem dominates {r : ℝ≥0} (hr : r ∈ Icc p.t 2) :
    (roll p X).mass r ≤ᵐ[P] mass Y (r-p.t) := by
  filter_upwards [read_mass g hr,g.measures _ (tsub_le_tsub_right hr.2 p.t)] with z hz ho
  rw [hz]
  change ((X (r-p.t) z).toMeasure.real univ) ≤ (Y (r-p.t) z).toMeasure.real univ
  exact ENNReal.toReal_mono (measure_ne_top _ _) (ho univ)

theorem read_local
    (h : Signed43.MassLaw P (after F p.t) R (sealed p) steps (2-p.t) d u (initial p) X)
    {v : ℝ≥0} (hv : v ∈ Icc p.t 2) :
    LocalOn P F p.t v ((roll p X).test v) := by
  obtain ⟨A,_,_,_,_,therm⟩ := h
  obtain ⟨J,hJ,mJ⟩ := (therm (v-p.t) (tsub_le_tsub_right hv.2 p.t)).2
  refine local_of_version (M:=fun r => plus45 (initial p) (A.weight (v-p.t)) J (r-p.t))
    hv.1 (back mJ) (fun r hr => (roll p X).adapted (F:=F) hv hr
      (read_adapted g ⟨hr.1,hr.2.trans hv.2⟩)) ?_
  intro r hr
  exact (hJ.survival _ (tsub_le_tsub_right hr.2 p.t)).trans (read_test g hv hr).symm

theorem read_regular
    (h : Signed43.MassLaw P (after F p.t) R (sealed p) steps (2-p.t) d u (initial p) X) :
    (∀ z, IsCadlag (fun r => regular45 X (2-p.t) r z)) ∧
      ∀ r ∈ Icc p.t 2, (roll p X).mass r =ᵐ[P] regular45 X (2-p.t) (r-p.t) := by
  obtain ⟨A,ha,_,_,hc,_⟩ := h
  exact ⟨hc,fun r hr =>
    (read_mass g hr).trans (ha.regular.version _ (tsub_le_tsub_right hr.2 p.t))⟩

end DS5.RealRows.Same43
