import Unified.Theory15.RecordLaw

open MeasureTheory ProbabilityTheory Set Filter SheTheorem TopologicalSpace
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Theory15
open Shift Resolve Stable

universe v
variable {Ω Δ : Type v} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
  {P : Measure Ω} {Q : Measure Δ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 m'}
  {X : Paths.Process Ω} {Y : Paths.Process Δ} {τ : Ω → ℝ≥0} {σ : Δ → ℝ≥0}
  {K : ℝ≥0 → Kernel State State} [∀ t, IsMarkovKernel (K t)]
  {stop : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))}
  {later : IsStoppingTime G (fun w => (σ w : WithTop ℝ≥0))}
  {A : Set Ω} {B : Set Δ}

abbrev Orbit := ℝ≥0 → State

structure Origin (K : ℝ≥0 → Kernel State State) (μ : State) (L : Measure Orbit) : Prop where
  prob : IsProbabilityMeasure L
  panels : ∀ J : Finset ℝ≥0, L.map (J.restrict (π:=fun _ => State)) = panelKernel K id J μ

structure OrbitKernel (K : ℝ≥0 → Kernel State State) where
  law : Kernel State Orbit
  origin : ∀ μ, Origin K μ (law μ)

omit [∀ t, IsMarkovKernel (K t)] in
instance OrbitKernel.markov (L : OrbitKernel K) : IsMarkovKernel L.law :=
  ⟨fun μ => (L.origin μ).prob⟩

omit [∀ t, IsMarkovKernel (K t)] in
theorem ScheduleLaw.origin {μ : State}
    (h : ScheduleLaw P X K (τ:=fun _ => 0) (isStoppingTime_const F 0))
    (hi : ∀ᵐ w ∂P, X 0 w = μ) :
    Origin K μ (P.map (futureRecord X (fun _ => 0) id)) := by
  refine ⟨(Measure.isProbabilityMeasure_map_iff (h.meas id).aemeasurable).mpr inferInstance,fun J => ?_⟩
  have he := h.panel (A:=univ) MeasurableSet.univ id J
  have h0 : P.map (Shift.state (fun _ => 0) X) = Measure.dirac μ := by
    rw [Measure.map_congr (show Shift.state (fun _ => 0) X =ᵐ[P] (fun _ => μ) from hi)]
    simp
  rw [Measure.restrict_univ,h0] at he
  exact he.trans (Measure.dirac_bind (panelKernel K id J).measurable μ)

omit [∀ t, IsMarkovKernel (K t)] in
theorem Origin.unique {μ : State} {L R : Measure Orbit}
    (h : Origin K μ L) (g : Origin K μ R) : L = R := by
  let : IsProbabilityMeasure L := h.prob
  exact IsProjectiveLimit.unique (α:=fun _ : ℝ≥0 => State)
    (P:=fun J => L.map (J.restrict (π:=fun _ => State))) (fun _ => rfl)
    (fun J => (g.panels J).trans (h.panels J).symm)

omit [∀ t, IsMarkovKernel (K t)] in
theorem OrbitKernel.unique (L R : OrbitKernel K) : L.law = R.law := by
  ext μ : 1
  exact (L.origin μ).unique (R.origin μ)

omit [∀ t, IsMarkovKernel (K t)] in
/-- Pointwise existence suffices. No measurable selection of solutions is needed. -/
theorem orbit_exists (h : ∀ μ, ∃ L, Origin K μ L) : Nonempty (OrbitKernel K) := by
  choose Z hz using h
  let : ∀ μ, IsProbabilityMeasure (Z μ) := fun μ => (hz μ).prob
  have mz : Measurable Z := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    intro S hs
    obtain ⟨J,D,hd,rfl⟩ := (mem_measurableCylinders _).mp hs
    have he : (fun μ => Z μ (cylinder J D)) = fun μ => panelKernel K id J μ D := by
      funext μ
      rw [← (hz μ).panels J,Measure.map_apply (Finset.measurable_restrict J) hd]
      rfl
    rw [he]
    exact (Measure.measurable_coe hd).comp (panelKernel K id J).measurable
  exact ⟨⟨⟨Z,mz⟩,hz⟩⟩

omit [∀ t, IsMarkovKernel (K t)] in
theorem ScheduleLaw.orbit (h : ScheduleLaw P X K stop) (L : OrbitKernel K)
    (ha : MeasurableSet[stop.measurableSpace] A) :
    (P.restrict A).map (futureRecord X τ id) = L.law ∘ₘ (P.restrict A).map (Shift.state τ X) := by
  refine IsProjectiveLimit.unique (α:=fun _ : ℝ≥0 => State)
    (P:=fun J => ((P.restrict A).map (futureRecord X τ id)).map
      (J.restrict (π:=fun _ => State))) (fun _ => rfl) ?_
  intro J
  dsimp only
  rw [h.panel ha id J,Measure.map_comp _ _ (Finset.measurable_restrict J)]
  have he : L.law.map (J.restrict (π:=fun _ => State)) = panelKernel K id J := by
    ext μ : 1
    rw [Kernel.map_apply _ (Finset.measurable_restrict J)]
    exact (L.origin μ).panels J
  rw [he]

end Unified.Theory15
