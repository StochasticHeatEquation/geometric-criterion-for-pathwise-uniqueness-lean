import Unified.Theory02.WhiteTerminal
import Unified.Theory01.JumpTerminal
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Local adapters for the two actual finite-activity powers. They do not
assume that a new joint limit has a prescribed solution marginal. -/
open MeasureTheory ProbabilityTheory Filter Set Unified SheTheorem
open SHEClosed.Actual SHEClosed.Actual.Slice SHEClosed.Actual.Tight
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.SpectralMarginal

attribute [local instance] Slice.measure_borel Slice.measure_countable

local notation "FM" => FiniteMeasure ℝ
local instance pmFM : TopologicalSpace.PseudoMetrizableSpace FM :=
  Slice.readings_inducing.pseudoMetrizableSpace

section Transport
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {qn : ℕ → ProbabilityMeasure E} {q : ProbabilityMeasure E} {read : E → FM}
    {p : ℕ → Marginal} {π : Marginal}

/-- The only per-level equality is for the *finite* law. -/
theorem identify_projection (joint : Tendsto qn atTop (𝓝 q))
    (hr : Continuous read) (marg : Tendsto p atTop (𝓝 π))
    (stage : ∀ n, (qn n : Measure E).map read = (p n : Measure FM)) :
    (q : Measure E).map read = (π : Measure FM) := by
  have hj := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous qn q joint hr
  have he : (fun n => (qn n).map read) = p := by
    funext n
    exact ProbabilityMeasure.toMeasure_injective (stage n)
  have hj' : Tendsto p atTop (𝓝 (q.map read)) := he ▸ hj
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hj' marg)

/-- No continuity-set hypothesis at the threshold. The two sides have
different endpoint conventions. -/
theorem threshold (joint : Tendsto qn atTop (𝓝 q))
    (hr : Continuous read) (ident : (q : Measure E).map read = (π : Measure FM))
    {g : FM → ℝ} (hg : Continuous g) (a : ℝ) :
    (π : Measure FM) {x | a < g x} ≤
        liminf (fun n => (qn n : Measure E) {x | a < g (read x)}) atTop ∧
    limsup (fun n => (qn n : Measure E) {x | a ≤ g (read x)}) atTop ≤
        (π : Measure FM) {x | a ≤ g x} := by
  have hopen : IsOpen {x | a < g x} := isOpen_lt continuous_const hg
  have hclosed : IsClosed {x | a ≤ g x} := isClosed_le continuous_const hg
  have he : q.map read = π := ProbabilityMeasure.toMeasure_injective ident
  have hj := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous qn q joint hr
  rw [he] at hj
  constructor
  · simpa only [Set.preimage_setOf_eq,ProbabilityMeasure.toMeasure_map,
      Measure.map_apply hr.measurable hopen.measurableSet] using
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto hj hopen
  · simpa only [Set.preimage_setOf_eq,ProbabilityMeasure.toMeasure_map,
      Measure.map_apply hr.measurable hclosed.measurableSet] using
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hj hclosed

/-- A lower bound for the approximations at a fixed *positive* level
persists as a lower bound for strict positivity under the power kernel. -/
theorem positive_from_finite (joint : Tendsto qn atTop (𝓝 q))
    (hr : Continuous read) (ident : (q : Measure E).map read = (π : Measure FM))
    {g : FM → ℝ} (hg : Continuous g) {a : ℝ} (ha : 0 < a)
    {c : ℝ≥0∞} (lower : ∀ᶠ n in atTop, c ≤ (qn n : Measure E) {x | a ≤ g (read x)}) :
    c ≤ (π : Measure FM) {x | 0 < g x} := by
  have h : c ≤ limsup (fun n => (qn n : Measure E) {x | a ≤ g (read x)}) atTop := by
    have hl : (fun _ : ℕ => c) ≤ᶠ[atTop]
        (fun n => (qn n : Measure E) {x | a ≤ g (read x)}) := lower
    simpa using (limsup_le_limsup hl)
  exact (h.trans (threshold joint hr ident hg a).2).trans
    (measure_mono (fun _ hx => ha.trans_le hx))

/-- Read a stage from any larger experiment. -/
theorem of_record {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → E} {Y : Ω → FM} (hr : Continuous read) (hx : Measurable X)
    (rep : (q : Measure E) = P.map X)
    (eq : ∀ᵐ ω ∂P, read (X ω) = Y ω) :
    (q : Measure E).map read = P.map Y := by
  rw [rep,Measure.map_map hr.measurable hx]
  exact Measure.map_congr eq

variable {γ : ℝ} {δ : Stable.Index} {t : ℝ≥0} {j : ℕ → ℕ}

/-- Arbitrary positive layers (including 1), arbitrary varying Gaussian
approximating spaces, and arbitrary continuous coordinate of a joint limit. -/
theorem white_packet {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)]
    [∀ n, (Fn n).IsRightContinuous]
    (D : ∀ n, Stable.MarkedPRM δ (Pn n) (Fn n)) (μ : FM)
    (hp : ∀ n, 0 < j n) (hj : Tendsto j atTop atTop)
    (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1) (ht : 0 < t)
    (X : ∀ n, Ωn n → E) (hx : ∀ n, Measurable (X n))
    (joint : Tendsto qn atTop (𝓝 q)) (hr : Continuous read)
    (rep : ∀ n, (qn n : Measure E) = (Pn n).map (X n))
    (eq : ∀ n, ∀ᵐ ω ∂Pn n, read (X n ω) =
      (gaussianPacket (D n) μ (hp n) hg.1 hg.2 t ω).2) :
    (q : Measure E).map read = (Theory02.WhiteTerminal.kernelLaw hg t μ : Measure FM) := by
  apply identify_projection joint hr (Theory02.WhiteTerminal.array_limit D μ hp hj hg ht)
  intro n
  exact of_record (Y:=fun ω => (gaussianPacket (D n) μ (hp n) hg.1 hg.2 t ω).2)
    hr (hx n) (rep n) (eq n)

/-- The stable packet theorem uses one actual underlying PRM with all
truncations on that space. The next adapter also permits other realizations
having those stage marginal laws. -/
theorem jump_packet {Ω : Type} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous]
    (D : Stable.MarkedPRM δ P F) (μ : FM)
    (hp : ∀ n, 0 < j n) (hj : Tendsto j atTop atTop)
    (hg : 1/δ.val ≤ γ ∧ γ < 1) (ht : 0 < t)
    (X : ℕ → Ω → E) (hx : ∀ n, Measurable (X n))
    (joint : Tendsto qn atTop (𝓝 q)) (hr : Continuous read)
    (rep : ∀ n, (qn n : Measure E) = P.map (X n))
    (eq : ∀ n, ∀ᵐ ω ∂P, read (X n ω) =
      (stablePacket D μ (hp n) hg.1 hg.2 t ω).2) :
    (q : Measure E).map read =
      (Theory01.JumpTerminal.kernelLaw.{0} δ hg t μ : Measure FM) := by
  apply identify_projection joint hr (Theory01.JumpTerminal.prescribed.{0} D μ hp hj hg ht)
  intro n
  exact of_record (Y:=fun ω => (stablePacket D μ (hp n) hg.1 hg.2 t ω).2)
    hr (hx n) (rep n) (eq n)

/-- For unrelated realizations at different finite levels only the
finite-law equation is used. The canonical sequence starts at k=2. -/
theorem jump_canonical (μ : FM) (hg : 1/δ.val ≤ γ ∧ γ < 1) (ht : 0 < t)
    (joint : Tendsto qn atTop (𝓝 q)) (hr : Continuous read)
    (stage : ∀ n, (qn n : Measure E).map read =
      (stableLaw (madeDriver δ) μ hg.1 hg.2 ht (k:=n+2) (Nat.succ_pos _) : Measure FM)) :
    (q : Measure E).map read =
      (Theory01.JumpTerminal.kernelLaw.{0} δ hg t μ : Measure FM) :=
  identify_projection joint hr (Theory01.JumpTerminal.finiteLimit.{0} μ hg ht) stage

theorem white_canonical (μ : FM) (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1) (ht : 0 < t)
    (joint : Tendsto qn atTop (𝓝 q)) (hr : Continuous read)
    (stage : ∀ n, (qn n : Measure E).map read =
      (gaussianLaw (madeDriver auxiliaryIndex) μ hg.1 hg.2 ht
        (k:=n+2) (Nat.succ_pos _) : Measure FM)) :
    (q : Measure E).map read =
      (Theory02.WhiteTerminal.kernelLaw hg t μ : Measure FM) :=
  identify_projection joint hr (Theory02.WhiteTerminal.finite_limit μ hg ht) stage

end Transport
end DotIntegrals.SpectralMarginal
end
