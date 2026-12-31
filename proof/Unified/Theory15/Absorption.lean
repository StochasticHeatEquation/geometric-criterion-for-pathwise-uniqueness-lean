import Unified.Theory15.ZeroStart

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Theory15
open Shift Resolve Stable

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {τ : Ω → ℝ≥0}
  {K : ℝ≥0 → Kernel State State} [∀ t, IsMarkovKernel (K t)]
  {n : ℕ} {B : Set Ω}

open TopologicalSpace
variable {γ α : ℝ} {b : Index} {μ : State} {ξ : Ω → State} {u : Paths.Field Ω}
  {t : Fin n → ℝ≥0}

omit [∀ t, IsMarkovKernel (K t)] in
theorem StoppedSample.from_start
    (h : StoppedSample P X K (τ:=fun _ => 0) (isStoppingTime_const F 0) (orderedGaps t))
    (hi : ∀ᵐ w ∂P, X 0 w = μ) :
    P.map (fun w i => X (t i) w) = calendarKernel K t μ := by
  have he := h.calendar (B:=univ) MeasurableSet.univ
  have h0 : P.map (Shift.state (fun _ => 0) X) = Measure.dirac μ := by
    rw [Measure.map_congr (show Shift.state (fun _ => 0) X =ᵐ[P] (fun _ => μ) from hi)]
    simp
  simp only [Measure.restrict_univ,zero_add,h0] at he
  exact he.trans (Measure.dirac_bind (calendarKernel K t).measurable μ)

theorem measurable_null_state : MeasurableSet ({0} : Set State) := by
  have eq : ({0} : Set State) = {x : State | (x : Measure ℝ) univ = 0} := by
    ext x
    exact (show x = 0 ↔ (x : Measure ℝ) univ = 0 by
      rw [Measure.measure_univ_eq_zero]
      exact ⟨fun hx => by rw [hx]; rfl,fun hx => Subtype.ext hx⟩)
  rw [eq]
  exact measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp
    measurable_subtypeVal) measurable_const

omit [∀ t, IsMarkovKernel (K t)] in
/-- A transition kernel absorbing at zero implies absorption at every
later time on a common event for each original stopping time. -/
theorem stopped_absorption [F.IsComplete P] (hp : RandomPaths P F α ξ X u)
    (tr : ∀ s, Transition P F X s (K s))
    (h0 : ∀ s, K s 0 = Measure.dirac 0)
    (stop : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) :
    ∀ᵐ w ∂P, Shift.state τ X w = 0 → ∀ s, X (τ w + s) w = 0 := by
  let A := Shift.state τ X ⁻¹' ({0} : Set State)
  have ha : MeasurableSet[stop.measurableSpace] A :=
    read_stopping stop hp.adapted hp.cadlag measurable_null_state
  have htime (s : ℝ≥0) : ∀ᵐ w ∂P, Shift.state τ X w = 0 → path τ X s w = 0 := by
    have he := Transition.event stop (tr s) hp ha measurable_null_state.compl
    have hzero : P (A ∩ path τ X s ⁻¹' ({0} : Set State)ᶜ) = 0 := by
      rw [he]
      apply setLIntegral_eq_zero (stop.measurableSpace_le _ ha)
      intro w hw
      change Shift.state τ X w = 0 at hw
      dsimp only
      rw [hw,h0,Measure.dirac_apply' _ measurable_null_state.compl]
      simp
    filter_upwards [show (A ∩ path τ X s ⁻¹' ({0} : Set State)ᶜ)ᶜ ∈ ae P by
      simpa [mem_ae_iff] using hzero] with w hw hw0
    exact by_contra fun hn => hw ⟨hw0,hn⟩
  filter_upwards [(hp.restart stop).cadlag,ae_all_iff.mpr fun i => htime (denseSeq ℝ≥0 i)]
    with w hc hw hw0 s
  apply tendsto_nhds_unique_of_frequently_eq (hc.isRightContinuous s)
    (tendsto_const_nhds (x:=(0:State)))
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨r,hr,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨i,hi⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (show s < r from hr))
  exact ⟨_,hsub hi,hw i hw0⟩

variable [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F} {N : MarkedPRM b P F}

theorem white_kernel_zero (W : WhiteNoise P F) (hg : 1/2 ≤ γ ∧ γ < 1) (s : ℝ≥0) :
    whiteKernel.{v} hg s 0 = Measure.dirac 0 := by
  simpa using (white_from_state (null_white W hg) s).symm

theorem jump_kernel_zero (N : MarkedPRM b P F) (hg : 1/b.val ≤ γ ∧ γ < 1) (s : ℝ≥0) :
    jumpKernel.{v} (b:=b) hg s 0 = Measure.dirac 0 := by
  simpa using (jump_from_state (null_jump N hg) s).symm

theorem white_joint_zero (W : WhiteNoise P F) (hg : 1/2 ≤ γ ∧ γ < 1) (t : Fin n → ℝ≥0) :
    calendarKernel (whiteKernel.{v} hg) t 0 = Measure.dirac 0 := by
  have h := white_sample (null_white W hg) (τ:=fun _ => 0)
    (isStoppingTime_const F 0) (orderedGaps t)
  simpa [show (0 : Fin n → State) = (fun _ => 0) from rfl] using (h.from_start (μ:=0) (ae_of_all _ fun _ => rfl)).symm

theorem jump_joint_zero (N : MarkedPRM b P F) (hg : 1/b.val ≤ γ ∧ γ < 1) (t : Fin n → ℝ≥0) :
    calendarKernel (jumpKernel.{v} (b:=b) hg) t 0 = Measure.dirac 0 := by
  have h := jump_sample (null_jump N hg) (τ:=fun _ => 0)
    (isStoppingTime_const F 0) (orderedGaps t)
  simpa [show (0 : Fin n → State) = (fun _ => 0) from rfl] using (h.from_start (μ:=0) (ae_of_all _ fun _ => rfl)).symm

theorem white_absorption (h : WhiteStart W γ ξ X u)
    (stop : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) :
    ∀ᵐ w ∂P, Shift.state τ X w = 0 → ∀ s, X (τ w + s) w = 0 :=
  stopped_absorption h.1.paths h.state_transition (white_kernel_zero W h.1.admissible) stop

theorem jump_absorption (h : JumpStart N γ ξ X u)
    (stop : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) :
    ∀ᵐ w ∂P, Shift.state τ X w = 0 → ∀ s, X (τ w + s) w = 0 :=
  stopped_absorption h.1.paths h.state_transition (jump_kernel_zero N h.1.admissible) stop

end Unified.Theory15
