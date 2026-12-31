import Unified.Theory15.DenseOrbit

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
  {K : ℝ≥0 → Kernel State State}
  {stop : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))}
  {later : IsStoppingTime G (fun w => (σ w : WithTop ℝ≥0))}
  {A : Set Ω} {B : Set Δ}

def forgetCad : CadOrbit → Orbit := Subtype.val

theorem forgetCad_meas : Measurable forgetCad := measurable_subtypeVal

theorem cad_measure_unique {U V : Measure CadOrbit}
    (h : U.map forgetCad = V.map forgetCad) : U = V := by
  apply cadRecord_unique
  have he := congrArg (Measure.map denseRecord) h
  rwa [Measure.map_map denseRecord_meas forgetCad_meas,
    Measure.map_map denseRecord_meas forgetCad_meas] at he

omit [IsProbabilityMeasure P] in
theorem CadVersion.forget (Z : CadVersion P X τ) :
    ((P.restrict A).map Z.path).map forgetCad =
      (P.restrict A).map (futureRecord X τ id) := by
  rw [Measure.map_map forgetCad_meas Z.meas]
  exact Measure.map_congr (ae_restrict_of_ae Z.agrees)

theorem ScheduleLaw.cad_origin {μ : State}
    (h : ScheduleLaw P X K (τ:=fun _ => 0) (isStoppingTime_const F 0))
    (hi : ∀ᵐ w ∂P, X 0 w = μ) (hc : ∀ᵐ w ∂P, IsCadlag (fun t => X t w)) :
    ∃ R : Measure CadOrbit, Origin K μ (R.map forgetCad) := by
  obtain ⟨Z⟩ := h.version (by unfold futureRecord; simpa using hc)
  refine ⟨P.map Z.path,?_⟩
  rw [Measure.map_map forgetCad_meas Z.meas,Measure.map_congr
    (show forgetCad ∘ Z.path =ᵐ[P] futureRecord X (fun _ => 0) id from Z.agrees)]
  exact h.origin hi

structure CadKernel (K : ℝ≥0 → Kernel State State) where
  law : Kernel State CadOrbit
  origin : ∀ μ, Origin K μ ((law μ).map forgetCad)

instance CadKernel.markov (L : CadKernel K) : IsMarkovKernel L.law :=
  ⟨fun μ => (Measure.isProbabilityMeasure_map_iff forgetCad_meas.aemeasurable).mp
    (L.origin μ).prob⟩

def CadKernel.coordinates (L : CadKernel K) : OrbitKernel K :=
  ⟨L.law.map forgetCad,fun μ => by
    rw [Kernel.map_apply _ forgetCad_meas]
    exact L.origin μ⟩

theorem CadKernel.unique (L R : CadKernel K) : L.law = R.law := by
  ext μ : 1
  exact cad_measure_unique ((L.origin μ).unique (R.origin μ))

/-- Work on the subtype itself. We do not assert that the subset of
càdlàg paths is measurable inside the uncountable product. -/
theorem cad_exists (h : ∀ μ, ∃ R : Measure CadOrbit, Origin K μ (R.map forgetCad)) :
    Nonempty (CadKernel K) := by
  choose R hr using h
  obtain ⟨L⟩ := orbit_exists (K:=K) fun μ => ⟨_,hr μ⟩
  have mR : Measurable R := by
    apply Measure.measurable_of_measurable_coe
    intro S hs
    have hS : MeasurableSet[MeasurableSpace.comap forgetCad inferInstance] S := hs
    obtain ⟨D,hd,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
    have he : (fun μ => R μ (forgetCad ⁻¹' D)) = fun μ => L.law μ D := by
      funext μ
      rw [← Measure.map_apply forgetCad_meas hd,(hr μ).unique (L.origin μ)]
    rw [he]
    exact L.law.measurable_coe hd
  exact ⟨⟨⟨R,mR⟩,hr⟩⟩

theorem ScheduleLaw.cad_law (h : ScheduleLaw P X K stop) (L : CadKernel K)
    (Z : CadVersion P X τ) (ha : MeasurableSet[stop.measurableSpace] A) :
    (P.restrict A).map Z.path = L.law ∘ₘ (P.restrict A).map (Shift.state τ X) := by
  apply cad_measure_unique
  rw [Z.forget,h.orbit L.coordinates ha,Measure.map_comp _ _ forgetCad_meas]
  rfl

def zeroCad : CadOrbit := ⟨fun _ => 0,continuous_const.isCadlag⟩

theorem CadKernel.zero (L : CadKernel K) (h : Origin K 0 (Measure.dirac 0)) :
    L.law 0 = Measure.dirac zeroCad := by
  apply cad_measure_unique
  rw [Measure.map_dirac' forgetCad_meas]
  exact (L.origin 0).unique h

end Unified.Theory15
