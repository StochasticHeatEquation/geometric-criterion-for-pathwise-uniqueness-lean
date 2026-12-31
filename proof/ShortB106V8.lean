import ShortRestartV8
import Unified.Local16.StrongSolutionsActual
import Unified.Local16.StrongRestartActual

/- This adapter uses the original B106 sources frozen at 08cf6cd. It is independent
   of any choice of a conditional law at exceptional starting measures. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace SheTheorem
open scoped NNReal ENNReal ProbabilityTheory Topology
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas)
open Group17.StableArray (fullArray fullArray_meas_filtered)
namespace Unified.Local16.ShortV8
open ClockRoot Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
set_option maxHeartbeats 1600000

variable {Ω E : Type*} [m : MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {ρ : Measure E} {N : Ω → E} {a γ q D : ℝ} {δ r : ℝ≥0}
    {μ : State} {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem shift_law {ξ : Ω → State} {Z : Ω → Cad} {b : Fixed a} {f : Reader E}
    (hn : Measurable N) (h : OnEvents P (Shift.filtration (τ:=fun _ => r) (at_stop F r))
      ξ N Z b γ ρ f) : FutureLaw P (F r) N ρ := by
  intro A ha B hb
  by_cases hp : P A = 0
  · have hz : P (A ∩ N ⁻¹' B) = 0 := measure_mono_null inter_subset_left hp
    rw [hz,hp,zero_mul]
  have hz : Shift.filtration (τ:=fun _ => r) (at_stop F r) 0 = F r := by
    simpa only [add_zero] using Shift.const F r 0
  have hc : MeasurableSet[Shift.filtration (τ:=fun _ => r) (at_stop F r) 0] A :=
    by rw [hz]; exact ha
  have hl := (h A hc hp).1
  rw [Shift.conditioned_map hc hp hn] at hl
  have e : ((P[|A]).map N) B = ρ B := congrArg (fun ν : Measure E => ν B) hl
  rw [Measure.map_apply hn hb,cond_apply (F.le r _ ha)] at e
  rw [← e,← mul_assoc,ENNReal.mul_inv_cancel hp (measure_ne_top P A),one_mul]

def pathsOf (f : Reader E) : FamilyPath E := fun p => (f p).val

theorem reader_meas {f : Reader E} (hf : Measurable f) (hD : 1+(δ:ℝ) ≤ D) (x q : ℝ) :
    Measurable (reading δ D x q (pathsOf f)) :=
  reading_meas (Y:=pathsOf f) (fun t => (measurable_pi_apply t).comp (measurable_subtypeVal.comp hf))
    (fun p => (f p).property) (by linarith) x q

variable [F.IsComplete P] [F.IsRightContinuous]

theorem white_conditional {W : WhiteNoise P F} {b : Fixed 2}
    (h : WhitePath W b.scheme γ μ X u) (hδ : 0 < δ) (hu : δ ≤ 1)
    (hD : 1+(δ:ℝ) ≤ D) (hd : D ≤ 128) (x : ℝ) (hj : 2*γ < q) (hqa : q < 2)
    (r : ℝ≥0) :
    ∀ᵐ w ∂P, (P⁻[restarted X r δ D x q | F r] w)^(1/q) ≤
      constant 2 γ q * (δ:ℝ≥0∞)^((1-2*γ/2)/2:ℝ) := by
  have had : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,h.range.1,h.range.2⟩
  obtain ⟨ρ,hρ,K,hK,f,hf⟩ := white_measurable_family b had
  have hh := reader_meas hf.measurable hD x q
  let V := Shift.randomWhite W (τ:=fun _ => r) (at_stop F r)
  have hn := white_meas V
  have he := shift_law hn (white_after_events (b:=b) h hf r)
  refine conditional_short had hj h.data.adapted hn he hh ?_ ?_
  · intro ν
    obtain ⟨S,hc,W',Y,v,y⟩ := white_source b had ν
    obtain ⟨hm,hr⟩ := white_original (b:=b) y hf
    have hY : SchemePath (.white W') b.scheme γ ν Y v := y
    exact fixed_reader hY hδ hu hD hd x hj hqa hh hm hr
  · filter_upwards [white_restart_all (b:=b) h hf r,white_record_shift W r] with w hw hs t
    change X (r+t) w = (f (X r w, whiteRecord V w)).val t
    rw [show whiteRecord V w = _ from hs]
    exact hw t

theorem marked_conditional {α : Stable.Index} {J : Stable.MarkedPRM α P F} {b : Fixed α.val}
    (h : MarkedPath J b.scheme γ μ X u) (hδ : 0 < δ) (hu : δ ≤ 1)
    (hD : 1+(δ:ℝ) ≤ D) (hd : D ≤ 128) (x : ℝ) (hj : α.val*γ < q) (hqa : q < α.val)
    (r : ℝ≥0) :
    ∀ᵐ w ∂P, (P⁻[restarted X r δ D x q | F r] w)^(1/q) ≤
      constant α.val γ q * (δ:ℝ≥0∞)^((1-α.val*γ/2)/α.val) := by
  have had : RootAux.Admissible α.val γ :=
    ⟨α.property.1,α.property.2.le,h.range.1,h.range.2⟩
  obtain ⟨ρ,hρ,K,hK,f,hf⟩ := marked_measurable_family α b had
  have hh := reader_meas hf.measurable hD x q
  let V := Shift.randomPRM J (τ:=fun _ => r) (at_stop F r)
  have hn := fullArray_meas_filtered V .all
  have he := shift_law hn (marked_after_events (b:=b) h hf r)
  refine conditional_short had hj h.data.adapted hn he hh ?_ ?_
  · intro ν
    obtain ⟨S,hc,J',Y,v,y⟩ := marked_source α b had ν
    obtain ⟨hm,hr⟩ := marked_original_map (b:=b) y hf
    have hY : SchemePath (.marked J') b.scheme γ ν Y v := y
    exact fixed_reader hY hδ hu hD hd x hj hqa hh hm hr
  · filter_upwards [marked_restart_all (b:=b) h hf r,marked_record_shift J r] with w hw hs t
    change X (r+t) w = (f (X r w, fullArray V .all w)).val t
    rw [show fullArray V .all w = _ from hs]
    exact hw t

/-- Both estimates with the same finite constant. The filtration on the
    right side is the original F at each deterministic restart time. -/
theorem short_backward_heat {L : Driver P F a} {b : Fixed a}
    (h : SchemePath L b.scheme γ μ X u)
    (hδ : 0 < δ) (hu : δ ≤ 1) (hD : 1+(δ:ℝ) ≤ D) (hd : D ≤ 128)
    (x : ℝ) (hj : a*γ < q) (hqa : q < a) :
    constant a γ q ≠ ∞ ∧
    (∫⁻ w, normedPeak δ D x μ (fun s => X s w) ^ q ∂P)^(1/q) ≤
      constant a γ q * (δ:ℝ≥0∞)^((1-a*γ/2)/a) ∧
    ∀ r : ℝ≥0, ∀ᵐ w ∂P, (P⁻[restarted X r δ D x q | F r] w)^(1/q) ≤
      constant a γ q * (δ:ℝ≥0∞)^((1-a*γ/2)/a) := by
  obtain ⟨hk,he⟩ := deterministic_short h hδ hu hD hd x hj hqa
  refine ⟨hk,he,?_⟩
  cases L with
  | white W => exact white_conditional (W:=W) (b:=b) h hδ hu hD hd x hj hqa
  | marked J => exact marked_conditional (J:=J) (b:=b) h hδ hu hD hd x hj hqa

end Unified.Local16.ShortV8
