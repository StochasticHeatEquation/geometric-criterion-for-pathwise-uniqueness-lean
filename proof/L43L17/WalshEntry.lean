import L43L17.BackWhite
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


/-- The factor √2 belongs to the physical Walsh integrand before the energy stop. -/
theorem walsh_driver (W : WhiteNoise P F)
    (hm : Signed43.MassLaw P (after F p.t) (WhiteRead45 (Shift.white W p.t))
      (sealed p) steps (2-p.t) d u (initial p) X) :
    OnWalsh e W := by
  apply white
  rw [et,ej]
  intro v hv
  obtain ⟨A,_,_,_,_,therm⟩ := hm
  obtain ⟨J,hJ,_⟩ := (therm (v-p.t) (tsub_le_tsub_right hv.2 p.t)).2
  obtain ⟨hp,hl,he⟩ := physical_white W reading_zero hJ.physical
  refine ⟨_,hp,hl,fun t z y h => ?_,ae_of_all _ (fun x h hy => ?_),?_⟩
  · rw [scale,restore_time _ _ h,mul_zero]
  · simp only [zeroExtendField,scale,restore_space hJ _ _ h hy,mul_zero,ite_self]
  filter_upwards [same_read g hJ hv (eq v hv) (rc v hv),he] with z hx hz r hr
  rw [hx r hr,hx p.t ⟨le_rfl,hv.1⟩]
  simp only [plus45,hz,add_tsub_cancel_of_le hr.1,tsub_self,add_zero]
  ring

end DS5.RealRows.Same43
