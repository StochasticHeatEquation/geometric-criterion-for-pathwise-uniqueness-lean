import L43L17.BackMark
import L43L17.Simultaneous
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


variable {l t : ℝ≥0} {f : ℝ≥0 × ℝ → ℝ}
    {G : ℝ≥0 → Ω → ℝ → ℝ} [F.IsRightContinuous]

open FarPair

variable (g : Scheduled (after F p.t) P (sealed p) steps (2-p.t) E B u b (initial p) X Y)
    (e : Label P F q H a K C c h) (et : e.t = p.t) (ej : e.J = p.ball)
    (eq : ∀ v ∈ Icc p.t 2, ∀ r ∈ Icc p.t v, e.X v r =ᵐ[P] (roll p X).test v r)
    (rc : ∀ v ∈ Icc p.t 2, ∀ᵐ z ∂P,
      IsRightContinuousOn (fun r => e.X v r z) (Icc p.t v))
include g et ej eq rc


/-- Every stopped clock uses the unshifted mark field of the same backward reading. -/
theorem marked_driver (D : MarkedPRM α P F)
    (hm : Signed43.MassLaw P (after F p.t) (stable45 (Shift.prm D p.t))
      (sealed p) steps (2-p.t) d u (initial p) X) :
    OnStable e D := by
  apply stable
  rw [et,ej]
  intro v hv
  obtain ⟨A,_,_,_,_,therm⟩ := hm
  obtain ⟨J,hJ,_⟩ := (therm (v-p.t) (tsub_le_tsub_right hv.2 p.t)).2
  obtain ⟨hp,J',hj,he⟩ := physical_mark D reading_zero hJ.physical
  refine ⟨baseMark (restore p.t (integrand45 (v-p.t) d u (A.weight (v-p.t)))),J',hp,fun z _ y h => restore_time z y h,
    ae_of_all _ (fun x h hy => restore_space hJ _ _ h hy),mark_finite hj v,hj,?_⟩
  filter_upwards [same_read g hJ hv (eq v hv) (rc v hv),he] with z hx hz r hr
  rw [hx r hr,hx p.t ⟨le_rfl,hv.1⟩]
  simp only [plus45,hz,add_tsub_cancel_of_le hr.1,tsub_self,add_zero]
  ring

end DS5.RealRows.Same43
