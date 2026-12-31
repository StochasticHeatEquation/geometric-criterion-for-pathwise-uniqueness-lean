import Left13
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

def Absorbs (X : Unified.Paths.Process Ω) (o : Ω) :=
  ∀ s t : ℝ≥0, s ≤ t → X s o = 0 → X t o = 0

def JumpLaw (X : Unified.Paths.Process Ω) (o : Ω) :=
  ∀ t : ℝ, 0 < t → LeftMeasure X o t ≤ (X t.toNNReal o : Measure ℝ) ∧
    (LeftMeasure X o t = 0 → (X t.toNNReal o : Measure ℝ) = 0)

theorem jump_cont {o : Ω} (hc : Continuous (fun t => X t o)) : JumpLaw X o := by
  intro t _
  rw [gaussian_order hc]
  exact ⟨le_rfl,id⟩

theorem past_state (P : Gen.Par) {o : Ω} (m : Matches D X o) (cy : IsCadlag (fun t => X t o))
    (jump : JumpLaw X o) (h : ℝ) (hh : 0 < h) (x t : ℝ) (ht : 0 ≤ t) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ (P.stateAt (D.m (t,o)) h x hh).z ∧
      Tendsto (fun r => (P.stateAt (D.m (r,o)) h x hh).z) (𝓝[<] t) (𝓝 l) := by
  unfold Matches at m
  simp only [stateAt,m]
  rcases ht.eq_or_lt with e|hp
  · refine ⟨_,integral_nonneg (fun y => (P.wp hh x y).le),le_rfl,?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Real.toNNReal_of_nonpos (show s ≤ 0 by exact (le_of_lt hs).trans_eq e.symm),
      Real.toNNReal_of_nonpos e.ge]
  have hc : Continuous (P.weight h x) := by unfold Gen.Par.weight;fun_prop
  have bd (y : ℝ) : ‖P.weight h x y‖ ≤ P.height h := by
    rw [Real.norm_eq_abs,abs_of_pos (P.wp hh x y)]
    exact P.bounded_weight hh x y
  let f := BoundedContinuousFunction.ofNormedAddCommGroup _ hc (P.height h) bd
  have cw : Continuous (fun m : FiniteMeasure ℝ => ∫ y, P.weight h x y ∂(m : Measure ℝ)) :=
    FiniteMeasure.continuous_integral f
  have hi : Integrable (P.weight h x) (X t.toNNReal o : Measure ℝ) :=
    (integrable_const (P.height h)).mono' hc.aestronglyMeasurable (Eventually.of_forall bd)
  exact ⟨∫ y, P.weight h x y ∂LeftMeasure X o t,integral_nonneg (fun y => (P.wp hh x y).le),
    integral_mono_measure (jump t hp).1 (Eventually.of_forall (fun y => (P.wp hh x y).le)) hi,
    (cw.tendsto _).comp (past cy hp)⟩

theorem mono_rate {A f : ℝ → ℝ} {t : ℝ}
    (eq : ∀ r ∈ Icc 0 t, A r = ∫ s in Ioc 0 r, f s) (hi : Integrable f (clockVol t))
    (hp : ∀ s, 0 ≤ f s) : MonotoneOn A (Icc 0 t) := by
  intro r hr s hs e
  rw [eq _ hr,eq _ hs]
  exact integral_mono_measure (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right e))
    (Eventually.of_forall hp) (hi.mono_measure
      (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right hs.2)))

theorem path_of_solution (P : Gen.Par) {o : Ω} (ha : 0 < a) (hj : 0 ≤ j)
    (m : Matches D X o) (r : Realized D X u a j T o)
    (cy : IsCadlag (fun t => X t o)) (jump : JumpLaw X o) (absorb : Absorbs X o) :
    pathLaw P D (a := a) (LeftMeasure X) o := by
  have en := (realize r ha hj).2
  refine ⟨?_,?_,fun _ ht => past_mass r cy ht,?_,?_,?_,?_,?_,
    fun h hh x v hv => past_state P m cy jump h hh x v hv.1⟩
  · intro s _
    rw [m]
    infer_instance
  · intro s hs
    rw [z_real r ha hs,m,anchor_eq ha]
  · exact mono_rate en.ej en.ij (fun s => integral_nonneg
      (fun y => Real.rpow_nonneg (u s.toNNReal o y).2 _))
  · exact mono_rate en.esq en.isq (fun s => integral_nonneg (fun y => sq_nonneg _))
  · intro s hs hz
    change D.m (s,o) = 0
    rw [m]
    exact (jump s hs.1).2 hz
  · intro s hs hz t ht
    rw [m] at hz ⊢
    have e : X s.toNNReal o = 0 := FiniteMeasure.toMeasure_injective hz
    rw [absorb _ _ (Real.toNNReal_mono ht.1) e]
    rfl
  · intro s hs
    exact ⟨by unfold LeftMeasure;infer_instance,past_anchor r ha cy hs⟩
