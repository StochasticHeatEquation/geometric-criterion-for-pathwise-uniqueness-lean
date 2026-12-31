import Actual.TerminalLaw
import Actual.FullSolution
import Unified.ResolveSemigroup
import Unified.CouplePRM
import Unified.CoupleJump
import Unified.Theory02.WhiteSpace

/- The only use of Theory02 is the generic filtered space lift. No Gaussian
stage, intensity or normalization enters the stable equation. -/
open Filter MeasureTheory ProbabilityTheory Unified Unified.Stable SheTheorem
open SHEClosed.Actual SHEClosed.Actual.Slice SHEClosed.Actual.Tight
open scoped NNReal ENNReal Topology

noncomputable section
namespace Unified.Theory01.JumpTerminal
universe v
attribute [local instance] Slice.measure_borel Slice.measure_countable

variable {δ : Index} {γ : ℝ} {μ : FiniteMeasure ℝ} {T : ℝ≥0}

/-- Use the original compensated equation even at the zero initial measure.
The fixed-time versions are part of the terminal witness. -/
theorem start {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM δ P F} {X : Paths.Process Ω} {u : Paths.Field Ω}
    (h : LocalWeakSolution D γ μ X u) (p : Paths.PathData P F δ.val μ X u) :
    Shift.JumpStart D γ (fun _ => μ) X u := by
  refine ⟨⟨h.admissible,⟨p.adapted,p.initial,p.cadlag,p.gaussian,p.predictable,p.leftDensity⟩,?_⟩,
    p.fixed⟩
  intro f hf
  obtain ⟨hi,I,hI,he⟩ := h.equation f hf
  exact ⟨I,hI,he.mono fun _ hw => ⟨hi,hw⟩⟩

/-- For a weak solution on the original space, Actual supplies the
fixed versions even when the initial measure does not have a density. -/
theorem original {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM δ P F} {X : Paths.Process Ω} {u : Paths.Field Ω}
    (h : LocalWeakSolution D γ μ X u) (t : ℝ≥0) :
    P.map (X t) = Shift.jumpKernel.{v} (b:=δ) h.admissible t μ :=
  Shift.jump_from_state (start h (Regularity.stable_paths h)) t

/-- The pullback retains the original PRM counts, their future independence,
the compensated integral and the fixed representatives. -/
theorem liftStart {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM δ P F} {X : Paths.Process Ω} {u : Paths.Field Ω}
    (h : Shift.JumpStart D γ (fun _ => μ) X u) :
    ∃ (S : Type v) (_ : MeasurableSpace S) (Q : Measure S) (_ : IsProbabilityMeasure Q)
      (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace S)) (_ : G.IsRightContinuous)
      (_ : G.IsComplete Q) (E : MarkedPRM δ Q G) (Y : Paths.Process S) (z : Paths.Field S),
      Shift.JumpStart E γ (fun _ => μ) Y z ∧ ∀ s, Q.map (Y s) = P.map (X s) := by
  obtain ⟨S,l,Q,hQ,G,hr,hc,e,hp,ha,hi⟩ := Theory02.WhiteTerminal.lift_space.{v} D.future
  let E := Couple.liftPRM D hp ha hi
  have hx := Couple.paths_lift hp ha h.1.paths
  have hf := Couple.fixed_lift hp h.2
  refine ⟨S,l,Q,hQ,G,hr,hc,E,fun t => X t ∘ e,fun t => u t ∘ e,
    ⟨⟨h.1.admissible,hx,?_⟩,hf⟩,?_⟩
  · intro f hf
    obtain ⟨I,hI,eq⟩ := h.1.equation f hf
    have hi := Couple.compensated_lift (E:=E) (D:=D) hp ha (fun _ => .refl _ _) hI
    exact ⟨fun t => I t ∘ e,hi,
      hp.quasiMeasurePreserving.ae eq⟩
  · intro s
    rw [← Measure.map_map ((h.1.paths.adapted s).mono (F.le s) le_rfl) hp.measurable,hp.map_eq]

/-- One terminal witness at a time, without a common sample space. -/
theorem identify (hg : 1/δ.val ≤ γ ∧ γ < 1) (μ : FiniteMeasure ℝ) (q : Marginal)
    (h : StableAt δ γ μ T q) :
    q.toMeasure = Shift.jumpKernel.{v} (b:=δ) hg T μ := by
  obtain ⟨Ω,m,P,hP,F,hc,hr,D,X,u,hw,hx,_,e⟩ := h
  obtain ⟨S,l,Q,hQ,G,r,c,E,Y,z,hs,eq⟩ := liftStart.{v} (start hw hx)
  exact e.symm.trans ((eq T).symm.trans (Shift.jump_from_state hs T))

/-- Canonical target in the topology used by Actual. -/
def kernelLaw (δ : Index) (hg : 1/δ.val ≤ γ ∧ γ < 1) (t : ℝ≥0)
    (μ : FiniteMeasure ℝ) : Marginal :=
  ⟨Shift.jumpKernel.{v} (b:=δ) hg t μ,inferInstance⟩

theorem commonLimit (hg : 1/δ.val ≤ γ ∧ γ < 1) {p : ℕ → Marginal}
    (h : TerminalClause (StableAt δ γ μ T) p) :
    Tendsto p atTop (𝓝 (kernelLaw.{v} δ hg T μ)) :=
  h.2 _ fun q hq => ProbabilityMeasure.toMeasure_injective (identify.{v} hg μ q hq)

theorem finiteLimit (μ : FiniteMeasure ℝ) (hg : 1/δ.val ≤ γ ∧ γ < 1) (ht : 0 < T) :
    Tendsto (fun n : ℕ => stableLaw (madeDriver δ) μ hg.1 hg.2 ht (k:=n+2) (Nat.succ_pos _))
      atTop (𝓝 (kernelLaw.{v} δ hg T μ)) :=
  commonLimit hg (stable_finite_terminal_law μ δ hg.1 hg.2 ht)

/-- The input driver may also be prescribed, with any positive sequence
of truncation indices tending to infinity. -/
theorem prescribed {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    (D : MarkedPRM δ P F) (μ : FiniteMeasure ℝ) {j : ℕ → ℕ} (hp : ∀ n, 0 < j n)
    (hj : Tendsto j atTop atTop) (hg : 1/δ.val ≤ γ ∧ γ < 1) (ht : 0 < T) :
    Tendsto (fun n => stableLaw D μ hg.1 hg.2 ht (hp n)) atTop
      (𝓝 (kernelLaw.{v} δ hg T μ)) :=
  commonLimit hg (stable_laws μ hp hj D hg.1 hg.2 ht)

theorem terminal_iff (hg : 1/δ.val ≤ γ ∧ γ < 1) (ht : 0 < T) {q : Marginal} :
    StableAt δ γ μ T q ↔ q = kernelLaw.{v} δ hg T μ := by
  refine ⟨fun h => ProbabilityMeasure.toMeasure_injective (identify.{v} hg μ q h),?_⟩
  intro e
  rw [e]
  exact (stable_finite_terminal_law μ δ hg.1 hg.2 ht).limit (finiteLimit.{v} μ hg ht)

theorem sameKernel (hg : 1/δ.val ≤ γ ∧ γ < 1) (ht : 0 < T) (μ : FiniteMeasure ℝ) :
    Shift.jumpKernel.{0} (b:=δ) hg T μ = Shift.jumpKernel.{v} (b:=δ) hg T μ :=
  identify.{v} hg μ (kernelLaw.{0} δ hg T μ) ((terminal_iff.{0} hg ht).mpr rfl)

/-- Characterize the terminal clause by the law on any given original
space. The reverse direction needs a positive time, since the witness
in StableAt must live in Type 0 even for an original space in Type v. -/
theorem original_iff {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM δ P F} {X : Paths.Process Ω} {u : Paths.Field Ω}
    (h : LocalWeakSolution D γ μ X u) (ht : 0 < T) (q : Marginal) :
    StableAt δ γ μ T q ↔ q.toMeasure = P.map (X T) := by
  rw [original h, terminal_iff.{v} h.admissible ht]
  exact ⟨fun e => congrArg ProbabilityMeasure.toMeasure e,
    fun e => ProbabilityMeasure.toMeasure_injective e⟩

end Unified.Theory01.JumpTerminal
