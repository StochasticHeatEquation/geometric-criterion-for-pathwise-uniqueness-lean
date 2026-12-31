import Unified.BridgeParts
import Unified.BridgeLocal
import Unified.BridgeAdd
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {g : Ω × Point → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]

variable {D : MarkedPRM a P F} {I J : ℝ≥0 → Ω → ℝ}

/-- Conventional local compensation, with no reference to an exhaustion,
clipping, convergence of approximants or the global clock. A decomposition
may be chosen freely. The first term is a càdlàg version of the localized
isometric integral. The second is the literal difference of integrals. -/
def Compensated (D : MarkedPRM a P F) (g : Ω × Point → ℝ) (I : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ f v : Ω × Point → ℝ, g = f + v ∧
    ∃ h : MarkedPredictable F f, MarkedPredictable F v ∧ LocalOne a P v ∧
    ∃ (L : Localization a P F f) (M : ℝ≥0 → Ω → ℝ),
      (∀ᵐ ω ∂P, IsCadlag (fun t => M t ω)) ∧
      (∀ t, M t =ᵐ[P] D.localized h L t) ∧
      ∀ᵐ ω ∂P, ∀ t, I t ω = M t ω + D.value v t ω

theorem Compensated.predictable (hi : Compensated D g I) : MarkedPredictable F g := by
  obtain ⟨f,v,rfl,h,k,_⟩ := hi
  exact Measurable.add h k

theorem Compensated.localCost (hi : Compensated D g I) : LocalCost a P g := by
  obtain ⟨f,v,rfl,h,k,hv,L,_⟩ := hi
  exact L.cost_finite.add hv.localCost h k

variable [F.IsComplete P]

theorem Compensated.isIntegral (hi : Compensated D g I) :
    IsIntegral D (fun ω p => g (ω,p)) I := by
  obtain ⟨f,v,rfl,h,k,hv,L,M,hc,he,hi⟩ := hi
  have hm := D.integral_spec L.cost_finite h
  have hn := hm.congr_path (hm.localized_unique h L hc he)
  have hy := (D.canonical_iff v _).mp (D.converges_one k hv)
  exact (IsIntegral.add (g := f) (f := v) hn hy L.cost_finite hv.localCost h k).congr_path
    (hi.mono fun _ hw t => (hw t).symm)

theorem Compensated.unique (hi : Compensated D g I) (hj : Compensated D g J) :
    ∀ᵐ ω ∂P, ∀ t, I t ω = J t ω := hi.isIntegral.unique hj.isIntegral

variable [F.IsRightContinuous]

theorem IsIntegral.compensated (hi : IsIntegral D (fun ω p => g (ω,p)) I)
    (h : MarkedPredictable F g) (hg : LocalCost a P g) : Compensated D g I := by
  obtain ⟨f,v,rfl,h,k,hs,hv⟩ := hg.parts h
  obtain ⟨L⟩ := Localization.nonempty_of_finite_on_horizon h hs
  have hm := D.integral_spec L.cost_finite h
  have hy := (D.canonical_iff v _).mp (D.converges_one k hv)
  exact ⟨f,v,rfl,h,k,hv,L,_,ae_of_all _ (D.integral_cadlag L.cost_finite h),
    hm.localized_eq h L,hi.unique (IsIntegral.add (g := f) (f := v) hm hy L.cost_finite hv.localCost h k)⟩

theorem compensated_iff (h : MarkedPredictable F g) :
    Compensated D g I ↔ LocalCost a P g ∧ IsIntegral D (fun ω p => g (ω,p)) I :=
  ⟨fun hi => ⟨hi.localCost,hi.isIntegral⟩,fun ⟨hg,hi⟩ => hi.compensated h hg⟩

theorem MarkedPRM.exists_compensated_iff (D : MarkedPRM a P F) (h : MarkedPredictable F g) :
    (∃ I, Compensated D g I ∧ Adapted F I ∧ Measurable (Function.uncurry I) ∧
      ∀ ω, IsCadlag (fun t => I t ω)) ↔ LocalCost a P g := by
  refine ⟨fun ⟨_,hi,_⟩ => hi.localCost,fun hg => ?_⟩
  exact ⟨_,(D.integral_spec hg h).compensated h hg,D.integral_adapted hg h,
    D.integral_joint hg h,D.integral_cadlag hg h⟩

end Unified.Stable
