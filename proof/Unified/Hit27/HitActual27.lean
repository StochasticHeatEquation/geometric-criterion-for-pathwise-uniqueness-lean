import Unified.Hit27.HitReader27
import Unified.Local16.StrongEveryActual

/- A single family of ordinary laws works for all starts and all cuts.
   The realization and the ordered pairs use the given driving noise. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open G23.JointLaw (WhiteData MarkedData whiteRecord white_meas)
open Group17.StableArray (fullArray fullArray_meas_filtered)
namespace Unified.Hit27
open Laplace30 Local16 Local16.ShortV8 Local16.ClockRoot
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Local16.Strong.cad_standard
set_option maxHeartbeats 1600000
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {a γ : ℝ} {μ : State}
    {X : Paths.Process Ω} {z : Paths.Field Ω}

structure Actual (D : Driver P F a) (B : Local16.Strong.Fixed a) (γ : ℝ)
    (X : Paths.Process Ω) (Q : ℝ≥0 → Terminal) : Prop where
  adapted : Adapted F X
  realization : Realized D B γ Q
  ordered : ∃ U : State → Paths.Process Ω, (∀ μ t, Measurable (U μ t)) ∧
    (∀ μ t, P.map (U μ t) = Q t μ) ∧
    ∀ μ ν : State, μ.toMeasure ≤ ν.toMeasure →
      ∀ᵐ w ∂P, ∀ t, (U μ t w).toMeasure ≤ (U ν t w).toMeasure
  probability : ∀ t μ, IsProbabilityMeasure (Q t μ)
  decreasing : ∀ t f L, Test f L → Decreases (value (Q t) f)
  restart : ∀ r t f L, Test f L →
    P[(fun w => payoff f (X (r+t) w)) | F r] =ᵐ[P] fun w => value (Q t) f (X r w)

theorem actual_from_reader {E : Type*} [MeasurableSpace E] {ρ : Measure E}
    [IsProbabilityMeasure ρ] {N : Ω → E} {A : Local16.Strong.Reader E}
    {D : Driver P F a} {B : Local16.Strong.Fixed a}
    (hx : Adapted F X) (ha : Measurable A) (hN : MeasurePreserving N P ρ)
    (hsol : ∀ μ : State, ∃ v : Paths.Field Ω,
      SchemePath D B.scheme γ μ (fun t w => (A (μ,N w)).val t) v)
    (ho : ∀ μ ν : State, μ.toMeasure ≤ ν.toMeasure → ∀ᵐ w ∂P, ∀ t,
      ((A (μ,N w)).val t).toMeasure ≤ ((A (ν,N w)).val t).toMeasure)
    (hr : ∀ r : ℝ≥0, ∃ M : Ω → E, Measurable M ∧ FutureLaw P (F r) M ρ ∧
      ∀ᵐ w ∂P, ∀ t, X (r+t) w = (A (X r w,M w)).val t) :
    ∃ Q, Actual D B γ X Q := by
  let Y (t : ℝ≥0) (p : State × E) := (A p).val t
  have hm (t) : Measurable (Y t) :=
    (measurable_pi_apply t).comp (measurable_subtypeVal.comp ha)
  let U := fun (μ : State) (t : ℝ≥0) (w : Ω) => Y t (μ,N w)
  have hv (μ t) : Measurable (U μ t) := (hm t).comp (measurable_const.prodMk hN.measurable)
  have hl (μ t) : P.map (U μ t) = marginal ρ (Y t) μ := marginal_map (hm t) hN μ
  refine ⟨fun t => marginal ρ (Y t),hx,?_,⟨U,hv,hl,ho⟩,
    fun t μ => marginal_prob (hm t) μ,?_,?_⟩
  · intro μ
    obtain ⟨v,hv⟩ := hsol μ
    exact ⟨U μ,v,hv,hl μ⟩
  · intro t f L hf
    exact marginal_decreases (hm t) hN (fun μ ν h => (ho μ ν h).mono fun _ hw => hw t) hf
  intro r t f L hf
  obtain ⟨M,hM,hLaw,hPath⟩ := hr r
  exact reader_restart (F.le r) (hx r) ((hx (r+t)).mono (F.le _) le_rfl)
    hM hLaw (hm t) (hPath.mono fun _ hw => hw t) hf

open Local16.Strong (Fixed at_stop white_on_every_input marked_on_every_input
  white_after_events marked_after_events white_record_shift marked_record_shift)

theorem white_actual {W : WhiteNoise P F} {B : Fixed 2}
    (h : WhitePath W B.scheme γ μ X z) :
    ∃ Q, Actual (.white W) B γ X Q := by
  have had : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,h.range.1,h.range.2⟩
  obtain ⟨ρ,hρ,K,hK,A,hA,_,H⟩ := white_on_every_input.{w} B had
  obtain ⟨hn,hs⟩ := H W
  refine actual_from_reader h.data.adapted hA.measurable hn
    (fun ν => ⟨_,(hs ν).1⟩) (fun ν => (hs ν).2.2.2.2) ?_
  intro r
  let V := Shift.randomWhite W (τ:=fun _ => r) (at_stop F r)
  have hm := white_meas V
  refine ⟨_,hm,shift_law hm (white_after_events (b:=B) h hA r),?_⟩
  filter_upwards [((hs μ).2.2.2.1 h).2 r,white_record_shift W r] with w hw he
  intro t
  change X (r+t) w = (A (X r w,whiteRecord V w)).val t
  rw [show whiteRecord V w = _ from he]
  exact hw t

theorem marked_actual {δ : Stable.Index} {D : Stable.MarkedPRM δ P F} {B : Fixed δ.val}
    (h : MarkedPath D B.scheme γ μ X z) :
    ∃ Q, Actual (.marked D) B γ X Q := by
  have had : RootAux.Admissible δ.val γ :=
    ⟨δ.property.1,δ.property.2.le,h.range.1,h.range.2⟩
  obtain ⟨ρ,hρ,K,hK,A,hA,_,H⟩ := marked_on_every_input.{w} δ B had
  obtain ⟨hn,hs⟩ := H D
  refine actual_from_reader h.data.adapted hA.measurable hn
    (fun ν => ⟨_,(hs ν).1⟩) (fun ν => (hs ν).2.2.2.2) ?_
  intro r
  let V := Shift.randomPRM D (τ:=fun _ => r) (at_stop F r)
  have hm := fullArray_meas_filtered V .all
  refine ⟨_,hm,shift_law hm (marked_after_events (b:=B) h hA r),?_⟩
  filter_upwards [((hs μ).2.2.2.1 h).2 r,marked_record_shift D r] with w hw he
  intro t
  change X (r+t) w = (A (X r w,fullArray V .all w)).val t
  rw [show fullArray V .all w = _ from he]
  exact hw t

theorem actual_restart {D : Driver P F a} {B : Fixed a}
    (h : SchemePath D B.scheme γ μ X z) :
    ∃ Q, Actual D B γ X Q := by
  cases D with
  | white W => exact white_actual (B:=B) (W:=W) h
  | marked J => exact marked_actual (B:=B) (D:=J) h

/-- The noise space and filtration may vary with the regularization index. -/
theorem ordinary_sequence {Ξ : ℕ → Type w} [m' : ∀ n, MeasurableSpace (Ξ n)]
    {P' : ∀ n, Measure (Ξ n)} [hP : ∀ n, IsProbabilityMeasure (P' n)]
    {F' : ∀ n, Filtration ℝ≥0 (m' n)} [hF : ∀ n, (F' n).IsComplete (P' n)]
    [hR : ∀ n, (F' n).IsRightContinuous]
    {D : ∀ n, Driver (P' n) (F' n) a} {B : ℕ → Fixed a} {ν : ℕ → State}
    {U : ∀ n, Paths.Process (Ξ n)} {y : ∀ n, Paths.Field (Ξ n)}
    (h : ∀ n, SchemePath (D n) (B n).scheme γ (ν n) (U n) (y n)) :
    ∃ Q : ℕ → ℝ≥0 → Terminal, (∀ n, Actual (D n) (B n) γ (U n) (Q n)) ∧
      (∀ n t μ, IsProbabilityMeasure (Q n t μ)) ∧
      (∀ n t, 0 < t → OrdinaryMean (Q n t) t) ∧
      (∀ n t f L, Test f L → Decreases (value (Q n t) f)) := by
  choose Q hQ using fun n => actual_restart (B:=B n) (h n)
  exact ⟨Q,hQ,fun n => (hQ n).probability,fun n _ ht => ordinary_mean (hQ n).realization ht,
    fun n => (hQ n).decreasing⟩

end Unified.Hit27
