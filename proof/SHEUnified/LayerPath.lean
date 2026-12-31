import SHEUnified.R3.StoppedMean
import Unified.Theory14.SourceAccepted
import Unified.Theory14.StoppedBridge

open MeasureTheory ProbabilityTheory Set Unified.Theory14 Unified.Theory14.Dual
open scoped NNReal ENNReal

namespace SHEUnified

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {D : Finset ℤ} {L : Model D} {T : ℝ≥0}
    {N : ℤ → Ω → Measure Raw} {f : ℤ → ℝ} {R : ℝ}
    {τ : Ω → WithTop ℝ≥0} {X U : ℝ≥0 × Ω → ℤ → ℝ}

/-- The stopped threshold bound controls the *actual* arrival list.
It includes the crossing time and also works on a layer that exits. -/
theorem layer_arrivals_finite (H : SitePRM P L T (positive N))
    (C : R3.StoppedChain L T P F N f R τ X U) :
    ∀ᵐ ω ∂P, (arrivals L N τ U ω).Finite := by
  have hr : 0 ≤ R := (mul_nonneg L.hl.le (Finset.sum_nonneg C.initial)).trans C.above.le
  let b := L.l * (R / L.l) ^ L.α
  have hb (i : ↥D) (p : ℝ≥0 × Ω) : Events.threshold L τ U i.val p ≤ b := by
    obtain ⟨hp,hm⟩ := Unified.Theory13.before_bound hr C.before C.left p
    exact (Unified.Theory13.threshold L.hl L.hα hp hm i.property (L.binary i i.property)).2
  filter_upwards [ae_all_iff.mpr fun i : ↥D => Events.accepted_records H i (hb i)] with ω h
  rw [← arrivals_positive]
  refine Source.finite_of_lists
    (fun i => Events.acceptedList (positive N i.val) b (Events.threshold L τ U i.val) ω) ?_
  intro i p
  rw [(h i).mem]
  simp only [Events.accept,arrivals,Events.threshold,mem_ofPred_eq,i.property,true_and]
  tauto

/-- One successful layer supplies the deterministic interlacing identities
on the entire interval, as well as finiteness of the accepted marks. -/
theorem layer_interlaces (H : SitePRM P L T (positive N))
    (C : R3.StoppedChain L T P F N f R τ X U)
    (init : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ ω → ∀ i ∈ D, X (0,ω) i = f i)
    (eqn : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ ω → Coordinates L T N τ X U ω) :
    ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ ω →
      Interlaces (scheme L) (pack D f) T time (flow L) (points D (positive N) ω)
        (sample D X ω) (sample D U ω) ∧
      (taken L T (points D (positive N) ω) (sample D U ω)).Finite := by
  filter_upwards [layer_arrivals_finite H C,H.legal_ae,init,eqn,C.changes]
    with ω hfin legal h0 heq hc safe
  have pos (r : ℝ≥0) (hr : (r : WithTop ℝ≥0) < τ ω) := (C.before ω r hr).1
  have ch : changes L N τ X U ω := hc
  have dyn := (heq safe).positive_axis.dynamics safe legal pos (C.left ω) ch.positive_axis
  have hu := pre_positive safe pos (C.left ω)
  have hfin' : (arrivals L (positive N) τ U ω).Finite := by rwa [arrivals_positive]
  have he : pack D (X (0,ω)) = pack D f := by
    funext j
    exact congrArg Real.toNNReal (h0 safe (coord j) (D.orderIsoOfFin rfl j).property)
  rw [he] at dyn
  exact ⟨dyn.interlaces,taken_of_localization safe hfin' hu⟩

/-- The state and mass needed for the limit are read at the same time
from the same layer. No consistency or safety of any other layer is used. -/
theorem layer_terminal (H : SitePRM P L T (positive N))
    (C : R3.StoppedChain L T P F N f R τ X U)
    (init : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ ω → ∀ i ∈ D, X (0,ω) i = f i)
    (eqn : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ ω → Coordinates L T N τ X U ω) :
    ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ ω →
      mass L (ext0 (pack D (X (T,ω)))) = mass L (X (T,ω)) ∧
      ∃ p : Unified.Theory14.Path (scheme L) (pack D f) (T : ℝ) time (flow L)
        (points D (positive N) ω), pack D (X (T,ω)) = p.state T := by
  filter_upwards [layer_interlaces H C init eqn] with ω h safe
  obtain ⟨he,hf⟩ := h safe
  constructor
  · unfold mass
    apply congrArg (L.l * ·)
    apply Finset.sum_congr rfl
    intro i hi
    rw [pack_ext0 (C.before ω T safe).1,ite_eq_left hi]
  · refine ⟨he.path hf,?_⟩
    change pack D (X (T,ω)) = sample D X ω (T : ℝ)
    simp [sample]

end SHEUnified
