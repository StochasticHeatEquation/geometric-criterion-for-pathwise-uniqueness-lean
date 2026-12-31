import KilledSchedule45

/-! Probabilities from an arbitrary prescribed earlier deterministic
time. The event at zero is evaluated on the starting support. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
set_option maxHeartbeats 1400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {U : Set ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} {T s : ℝ≥0} {L : ℝ}
    {ξ : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage}
    {z : Stage} {A : Calendar45} {t : ℝ≥0} {W : WhiteNoise P F} {R : Noise45 Ω}

open RegularizedBounds (mass)
open Unified.Gaussian (pair)
open Unified.Resolve
open Unified.Theory10.Window

def event45 (G : Set (ℝ≥0 × ℝ)) (s t : ℝ≥0) (x : ℝ) : Set Traj :=
  {w | ∀ q ≤ t-s, (s+q,x+w q) ∈ G}

def survive45 (G : Set (ℝ≥0 × ℝ)) (s t : ℝ≥0) (x : ℝ) :=
  Wiener.real (event45 G s t x)

def exit45 (G : Set (ℝ≥0 × ℝ)) (s t : ℝ≥0) (x : ℝ) :=
  Wiener.real {w : Traj | ∃ q ≤ t-s, (s+q,x+w q) ∉ G}

theorem CalendarOf45.event (h : CalendarOf45 A G r T)
    (hs : s ≤ t) (ht : t ≤ T) {x : ℝ} (hx : (s,x) ∈ G) :
    A.stays s t x =ᵐ[Wiener] event45 G s t x := by
  filter_upwards [Wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hw
  change w 0 = 0 at hw
  change (∀ q ≤ t-s, (s+q,x+w q) ∈ A.graph) ↔ (∀ q ≤ t-s, (s+q,x+w q) ∈ G)
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  rcases eq_or_lt_of_le (show 0 ≤ s+q from bot_le) with e|e
  · have hs0 : s = 0 := le_bot_iff.mp ((show s ≤ s+q from le_self_add).trans_eq e.symm)
    have hq0 : q = 0 := le_bot_iff.mp ((show q ≤ s+q from le_add_self).trans_eq e.symm)
    subst s q
    rw [hw,add_zero,add_zero]
    exact iff_of_true (h.initial x hx) hx
  exact h.agrees e ((add_le_of_le_tsub_left_of_le hs hq).trans ht) _

theorem CalendarOf45.values (h : CalendarOf45 A G r T)
    (hs : s ≤ t) (ht : t ≤ T) {x : ℝ} (hx : (s,x) ∈ G) :
    A.weight t (s,x) = survive45 G s t x ∧
      1 - A.weight t (s,x) = exit45 G s t x := by
  have e := h.event hs ht hx
  have hm : MeasurableSet (A.stays s t x) :=
    measurable_prodMk_left (x := (s,x)) (A.joint_open t).measurableSet
  refine ⟨congrArg ENNReal.toReal (measure_congr e),?_⟩
  change 1 - Wiener.real (A.stays s t x) = _
  rw [← probReal_compl_eq_one_sub hm]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [e] with w hw
  simp only [mem_compl_iff]
  rw [hw]
  simp [event45]

theorem CalendarOf45.reads (h : CalendarOf45 A G r T)
    (hs : s ≤ t) (ht : t ≤ T) (μ : FiniteMeasure ℝ)
    (hx : ∀ᵐ x ∂μ.toMeasure, (s,x) ∈ G) :
    massRead (A.weight t) s μ = (∫ x, survive45 G s t x ∂μ.toMeasure) ∧
    (μ.mass : ℝ) - massRead (A.weight t) s μ = ∫ x, exit45 G s t x ∂μ.toMeasure := by
  refine ⟨integral_congr_ae (hx.mono fun x e => (h.values hs ht e).1),?_⟩
  have hi : Integrable (fun x => A.weight t (s,x)) μ.toMeasure :=
    Integrable.of_bound ((A.weight_meas t).comp measurable_prodMk_left).aestronglyMeasurable 1
      (ae_of_all _ fun x => A.weight_bound t (s,x))
  rw [← mass_eq45,massRead,← integral_sub (integrable_const _) hi]
  exact integral_congr_ae (hx.mono fun x e => (h.values hs ht e).2)

end Unified.DotTakeover.L44
