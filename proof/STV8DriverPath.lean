import STV8DriverKilled

/-! The càdlàg test is the same plus45 version throughout each
physical interval. Its absolute-clock integral is never assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.Group19.Killed (Right FixedPull)
open DS5.Success.V8 (pullMass transported_edits)
open Group06.Disjoint Unified.Stable
open FarPair (clk cut mark ds)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Sign
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H a A h K q k b ε : ℝ} {J : ℕ}
    {t r v : ℝ≥0} {S D : Set Ω} {θ η : Ω → Ω} {Z : ℝ≥0 → Ω → ℝ}

variable {j : Stable.Index} {V : MarkedPRM j P F}
    {g : Ω → ℝ≥0 → ℝ → ℝ} {I : ℝ≥0 → Ω → ℝ}
    {L : Ω → Point → ℝ}

open Unified.Theory10 Unified.Theory10.Window Unified.DotTakeover.L44
open SHEUnified.PairFive.Separate.Absolute (graph fits_window transition)
open DS5.RealRows.Sign.Elapsed (atCut future)
variable [F.IsComplete P]
    {u₀ : Trial P F q H a K A (s J)}
    {ν : Ω → State} {M : ℝ≥0 → Ω → ℝ} {hk : 0 < K} {small : s J ≤ 1/8}
set_option synthInstance.maxSize 820

namespace Killed
variable (d : Killed V u₀ ν M) (hk : 0 < K) (small : s J ≤ 1/8)

theorem query_mart (hv : v ∈ Icc u₀.t 2) :
    Martingale (fun r : Icc u₀.t v => d.read v r.val) (interval F u₀.t v) P := by
  have m := (d.terminal hv).law.mart
  refine ⟨fun r => ?_,?_⟩
  · have h := m.stronglyMeasurable (r.val-u₀.t)
    rw [atCut,Shift.const,add_tsub_cancel_of_le r.property.1] at h
    exact h
  intro i j le
  have h := m.condExp_ae_eq (tsub_le_tsub_right (show i.val ≤ j.val from le) u₀.t)
  rw [atCut,Shift.const,add_tsub_cancel_of_le i.property.1] at h
  exact h

theorem query_local (hv : v ∈ Icc u₀.t 2) : LocalOn P F u₀.t v (d.read v) := by
  refine ⟨fun _ _ => ⊤,monotone_const,
    fun n => (isLocalizingSequence_const_top F P).isStoppingTime n,
    fun _ _ => le_top,ae_of_all _ fun _ => Eventually.of_forall fun _ => le_top,?_⟩
  intro n
  have e : (fun r : Icc u₀.t v => stoppedProcess (d.read v) (fun _ => ⊤) r.val) =
      (fun r : Icc u₀.t v => d.read v r.val) := by
    funext r z
    exact stoppedProcess_eq_of_le le_top
  rw [e]
  exact d.query_mart hv

variable [F.IsRightContinuous]

theorem source : Elapsed.Tests V u₀.t (d.origin hk small).ball d.read := by
  intro v hv
  let g := fun z s y => integrand45 (v-u₀.t) d.c d.u (d.cal.weight (v-u₀.t)) s z y
  have h := d.terminal hv
  have hi : Compensated (future V u₀.t) (mark g) (d.noise v) := h.physical
  have early (w : Ω) (s : ℝ≥0) (y : ℝ) (hs : s ∉ Ioc 0 (v-u₀.t)) :
      g w s y = 0 := by simp only [g,integrand45,hs,↓reduceIte]
  refine ⟨g,d.noise v,hi,early,?_,?_⟩
  · intro w r y _ hy
    apply h.support r w y
    intro he
    apply hy
    rw [add_comm]
    exact fits_window he u₀.t
  · obtain ⟨_,_,eq⟩ := Elapsed.unshift hi (fun w y => early w 0 y (fun h => lt_irrefl _ h.1))
    filter_upwards [eq] with w hw r _
    have h₀ := hw 0
    rw [add_zero,sub_self] at h₀
    simp only [read,plus45,tsub_self,add_tsub_cancel_right,h₀,add_zero]

theorem physical : PhysicalTests V u₀.t (d.origin hk small).ball d.read :=
  (d.source hk small).physical

end Killed
end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.Killed.query_local
#print axioms DS5.RealRows.Sign.Killed.physical

