import Unified.Theory15.WeakRecord
import Unified.Theory15.ActualOrbit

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

abbrev RecordSpace := ℕ → State

def denseRecord (p : Orbit) : RecordSpace := fun i => p (denseSeq ℝ≥0 i)

theorem denseRecord_meas : Measurable denseRecord :=
  Measurable.of_eval fun i => measurable_pi_apply (denseSeq ℝ≥0 i)

theorem ScheduleLaw.dense_test (h : ScheduleLaw P X K stop) (L : OrbitKernel K)
    {f : RecordSpace → ℝ} (mf : Measurable[borel RecordSpace] f)
    (hi : Integrable (fun w => f (futureRecord X τ (denseSeq ℝ≥0) w)) P) :
    P[fun w => f (futureRecord X τ (denseSeq ℝ≥0) w) | stop.measurableSpace] =ᵐ[P]
      fun w => ∫ z, f z ∂(L.law (Shift.state τ X w)).map denseRecord := by
  have mf' : Measurable f := mf.mono (le_of_eq recordBorel.measurable_eq.symm) le_rfl
  have mp : Measurable[stop.measurableSpace.prod inferInstance] (fun x : Ω × Orbit =>
      f (denseRecord x.2)) :=
    (mf'.comp denseRecord_meas).comp (@measurable_snd Ω Orbit stop.measurableSpace _)
  simp_rw [integral_map_of_stronglyMeasurable denseRecord_meas mf'.stronglyMeasurable]
  exact (h.past_readout L mp hi).2

theorem ScheduleLaw.track_distribution (h : ScheduleLaw P X K stop) (L : OrbitKernel K) :
    ∀ᵐ w ∂P, @condDistrib Ω Ω Couple.Track _ _ _ m stop.measurableSpace
      (Couple.encodePath ∘ futureRecord X τ id) id P _ w =
        (L.law (Shift.state τ X w)).map Couple.encodePath :=
  h.conditional_image L Couple.measurable_encodePath

abbrev CadOrbit := {p : Orbit // IsCadlag p}

def cadRecord (p : CadOrbit) : RecordSpace := denseRecord p.val

theorem cadRecord_meas : Measurable cadRecord := denseRecord_meas.comp measurable_subtypeVal

theorem cadRecord_injective : Function.Injective cadRecord := by
  intro p q he
  exact Subtype.ext (Couple.encodePath_inj p.property q.property
    (funext fun i => congrArg Resolve.code (congrFun he i)))

/-- On càdlàg paths, countably many state readings generate the full
coordinate sigma algebra. This uses right limits, including at time zero. -/
theorem cadRecord_sigma :
    MeasurableSpace.comap cadRecord (borel RecordSpace) = (inferInstance : MeasurableSpace CadOrbit) := by
  rw [← recordBorel.measurable_eq]
  refine le_antisymm (measurable_iff_comap_le.mp cadRecord_meas) ?_
  let g := MeasurableSpace.comap cadRecord inferInstance
  have hm : Measurable[g] cadRecord := fun _ hs => ⟨_,hs,rfl⟩
  have lemma' {E : Type} [MeasurableSpace E] {f : E → CadOrbit}
      (hf : Measurable (cadRecord ∘ f)) :
      Measurable (fun e => (f e).val) :=
    Couple.measurable_of_track (fun e => (f e).property)
      (Measurable.of_eval fun i => Resolve.measurable_code.comp
        ((measurable_pi_apply i).comp hf))
  have hc : Measurable[g] (Subtype.val : CadOrbit → Orbit) :=
    @lemma' CadOrbit g id hm
  exact measurable_iff_comap_le.mp hc

theorem cadRecord_unique {U V : Measure CadOrbit} (he : U.map cadRecord = V.map cadRecord) :
    U = V := by
  ext S hs
  have ht : MeasurableSet[MeasurableSpace.comap cadRecord inferInstance] S := by
    rw [recordBorel.measurable_eq,cadRecord_sigma]
    exact hs
  obtain ⟨D,hD,rfl⟩ := MeasurableSpace.measurableSet_comap.mp ht
  rw [← Measure.map_apply cadRecord_meas hD,← Measure.map_apply cadRecord_meas hD,he]

structure CadVersion (P : Measure Ω) (X : Paths.Process Ω) (τ : Ω → ℝ≥0) where
  path : Ω → CadOrbit
  meas : Measurable path
  agrees : (fun w => (path w).val) =ᵐ[P] futureRecord X τ id

omit [IsProbabilityMeasure P] in
theorem ScheduleLaw.version (h : ScheduleLaw P X K stop)
    (hc : ∀ᵐ w ∂P, IsCadlag (futureRecord X τ id w)) : Nonempty (CadVersion P X τ) := by
  obtain ⟨Z,mz,hz,ez⟩ := Couple.reconstruct_path (L:=P)
    (Couple.measurable_encodePath.comp (h.meas id)) (hc.mono fun w hw => ⟨_,hw,rfl⟩)
  refine ⟨⟨fun w => ⟨Z w,hz w⟩,mz.subtype_mk,?_⟩⟩
  filter_upwards [hc,ez] with w hw he
  exact Couple.encodePath_inj (hz w) hw he

omit [IsProbabilityMeasure P] in
theorem CadVersion.dense (Z : CadVersion P X τ) :
    ((P.restrict A).map Z.path).map cadRecord =
      (P.restrict A).map (futureRecord X τ (denseSeq ℝ≥0)) := by
  rw [Measure.map_map cadRecord_meas Z.meas]
  exact Measure.map_congr ((ae_restrict_of_ae Z.agrees).mono fun w hw =>
    congrArg denseRecord hw)

omit [IsProbabilityMeasure P] in
theorem ScheduleLaw.common_cad (h : ScheduleLaw P X K stop) (g : ScheduleLaw Q Y K later)
    (U : CadVersion P X τ) (V : CadVersion Q Y σ)
    (ha : MeasurableSet[stop.measurableSpace] A) (hb : MeasurableSet[later.measurableSpace] B)
    (hi : (P.restrict A).map (Shift.state τ X) = (Q.restrict B).map (Shift.state σ Y)) :
    (P.restrict A).map U.path = (Q.restrict B).map V.path := by
  apply cadRecord_unique
  rw [U.dense,V.dense,h.common g ha hb hi]

end Unified.Theory15
