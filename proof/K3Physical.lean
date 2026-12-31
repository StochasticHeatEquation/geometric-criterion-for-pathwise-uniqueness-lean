import K3EntryV2
import CriticalZoom
import OffBox
import SHEUnified.R2B.TerminalMeasureLimit
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Metrizable.Basic

noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace SheTheorem CriticalGeometry
open scoped NNReal ENNReal

namespace SHEUnified.K3.Physical
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
local instance : PseudoMetrizableSpace (FiniteMeasure ℝ) :=
  SHEUnified.R2B.read_inducing.pseudoMetrizableSpace

abbrev State := FiniteMeasure ℝ

def box (L : ℝ) : Set State := {ν | L⁻¹ ≤ heatMoment ν 1 ∧ heatMoment ν 128 ≤ L}
def starts (L M : ℝ) : Set State := {ν | ν ∈ box (2*L) ∧ ν (Icc (-M) M)ᶜ = 0}
def target (L ε : ℝ) : Set State :=
  {ν | L⁻¹ < heatMoment ν 1 ∧ heatMoment ν 128 < L - 2*ε}

theorem heat_cont {t : ℝ} (ht : 0 < t) : Continuous (fun ν : State => heatMoment ν t) := by
  refine FiniteMeasure.continuous_integral_of_continuous_of_norm_le
    (heatKernel t 0) (continuous_heatKernel ht) ?_
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (heatKernel_nonneg _ _)]
  exact heatKernel_le_at_zero ht x

theorem box_closed (L : ℝ) : IsClosed (box L) :=
  (isClosed_le continuous_const (heat_cont zero_lt_one)).inter
    (isClosed_le (heat_cont (show (0:ℝ) < 128 by norm_num)) continuous_const)

theorem target_open (L ε : ℝ) : IsOpen (target L ε) :=
  (isOpen_lt continuous_const (heat_cont zero_lt_one)).inter
    (isOpen_lt (heat_cont (show (0:ℝ) < 128 by norm_num)) continuous_const)

theorem starts_compact (L : ℝ) {M : ℝ} (hm : 0 < M) : IsCompact (starts L M) := by
  have hp : (0:ℝ) < 128 := by norm_num
  obtain ⟨x,_,hx⟩ := (show IsCompact (Icc (-M) M) from isCompact_Icc).exists_isMinOn
    (nonempty_Icc.mpr (by linarith : -M ≤ M)) (continuous_heatKernel hp).continuousOn
  let c := heatKernel 128 x
  have cp : 0 < c := heatKernel_pos hp x
  let C := (2*L/c).toNNReal
  have bound (ν : State) (h : ν ∈ starts L M) : ν.mass ≤ C := by
    have hν : ∀ᵐ y ∂(ν : Measure ℝ), y ∈ Icc (-M) M :=
      ae_iff.mpr ((ν.null_iff_toMeasure_null _).mp h.2)
    have ik : Integrable (heatKernel 128) (ν : Measure ℝ) := by
      refine (integrable_const (heatKernel 128 0)).mono' (continuous_heatKernel hp).aestronglyMeasurable ?_
      filter_upwards with y
      rw [Real.norm_eq_abs,abs_of_nonneg (heatKernel_nonneg _ _)]
      exact heatKernel_le_at_zero hp _
    have m : (∫ _ : ℝ, c ∂(ν : Measure ℝ)) ≤ heatMoment ν 128 :=
      integral_mono_ae (integrable_const _) ik (hν.mono fun y hy => hx hy)
    rw [integral_const,smul_eq_mul] at m
    have a : (ν.mass : ℝ) ≤ 2*L/c := (le_div_iff₀ cp).mpr (m.trans h.1.2)
    exact NNReal.coe_le_coe.mp (a.trans (Real.le_coe_toNNReal _))
  have e : starts L M =
      {ν : State | ν.mass ≤ C ∧ ν (Icc (-M) M)ᶜ = 0} ∩ box (2*L) := by
    ext ν
    exact ⟨fun h => ⟨⟨bound ν h,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  rw [e]
  exact (isCompact_setOfPred_finiteMeasure_le_of_isCompact C isCompact_Icc).inter_right
    (box_closed _)

theorem zoom_moment (ν : State) {b t : ℝ} (hb : 0 < b) (ht : 0 < t) (k : ℝ) :
    heatMoment (zoomState ν b k 0) t = b^(-k) * heatMoment ν (b*t) := by
  simpa only [heatMoment,zoomState,FiniteMeasure.toMeasure_mk,Unified.HeatStart.evolve,
    mul_zero,add_zero,zero_sub,heatKernel_neg] using heatZoom ν hb ht k 0 0

theorem event_open {b : ℝ} (hb : 0 < b) (k L ε : ℝ) :
    IsOpen {ν : State | zoomState ν b k 0 ∈ target L ε} := by
  have c (t : ℝ) (ht : 0 < t) :
      Continuous (fun ν : State => heatMoment (zoomState ν b k 0) t) := by
    simp_rw [zoom_moment _ hb ht]
    exact continuous_const.mul (heat_cont (mul_pos hb ht))
  exact (isOpen_lt continuous_const (c 1 zero_lt_one)).inter
    (isOpen_lt (c 128 (by norm_num)) continuous_const)

/-- Each witness includes its probability space and solution. Both laws
are unzoomed time-(1-b) laws. Only the one-time consequence of the
regularization-limit theorem with power-law identification is required. -/
theorem compact_entry {W : Type*}
    (initial : W → State) (law : W → ProbabilityMeasure State)
    (power : State → ProbabilityMeasure State)
    (offset : W → ℝ) (active : W → Set ℝ)
    {b M : ℝ} (hb : 0 < b) (hm : 0 < M) (k L ε r : ℝ)
    (limit : ∀ w : ℕ → W, (∀ n, initial (w n) ∈ starts L M) →
      (∀ n, 0 < offset (w n)) → Tendsto (offset ∘ w) atTop (𝓝 0) →
      (∀ a d : ℝ, ∀ᶠ n in atTop, Icc a d ⊆ active (w n)) →
      ∀ x ∈ starts L M, Tendsto (initial ∘ w) atTop (𝓝 x) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (law ∘ w ∘ ψ) atTop (𝓝 (power x)))
    (lower : ∀ x ∈ box (2*L), ENNReal.ofReal (8 * b ^ r) ≤
      (power x : Measure State) {ν | zoomState ν b k 0 ∈ target L ε}) :
    ∃ ξ > (0:ℝ), ∃ R > (0:ℝ), ∀ w, offset w ∈ Ioc 0 ξ →
      Icc (-R) R ⊆ active w → initial w ∈ starts L M →
      ENNReal.ofReal (6 * b ^ r) ≤
        (law w : Measure State) {ν | zoomState ν b k 0 ∈ target L ε} :=
  Entry.compact_regularized_entry_of_limit (starts_compact L hm).isSeqCompact
    (event_open hb k L ε) initial law power offset active limit hb r (fun x hx => lower x hx.1)

#check compact_entry
#print axioms heat_cont
#print axioms box_closed
#print axioms target_open
#print axioms starts_compact
#print axioms zoom_moment
#print axioms event_open
#print axioms compact_entry
end SHEUnified.K3.Physical
