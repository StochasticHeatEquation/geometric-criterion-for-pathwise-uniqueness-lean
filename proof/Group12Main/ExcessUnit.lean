import Group12Main.ExcessFixed

/- The remaining hypothesis is a construction problem for weak
   solutions. It contains no window estimates or spectral data. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified Unified.Shift Unified.Resolve Unified.Local18 Unified.Local17.Physical
open SHEClosed.Actual.Regularity
open scoped NNReal ENNReal BoundedContinuousFunction
namespace SHEUnified.Group12.Increment
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {X U Z : Paths.Process Ω} {μ δ ν : FM} {u v : Paths.Field Ω}
    {p : Parameters} {α γ : ℝ} {i : Option Stable.Index}


def Driven (w : OrderedWeakPair.{v} i γ ν δ) : Prop :=
  letI := w.m
  letI := w.pr
  letI := w.ic
  letI := w.rc
  ∃ u v : Paths.Field w.Ω,
    Paths.WeakData w.P w.F (orderedAlpha i) ν w.U u ∧
    Paths.WeakData w.P w.F (orderedAlpha i) δ w.Z v ∧
    Equations i γ w.P w.F (ν+δ) δ w.X w.Z u v

def ExcessCoupling (α γ : ℝ) : Prop :=
  ∀ i : Option Stable.Index, orderedAlpha i = α →
    ∀ ν δ : FM, ν ≠ 0 → δ ≠ 0 →
      Unified.Local17.Physical.moment δ 4 < 1 →
      Unified.Local17.Physical.moment δ 4 < Unified.Local17.Physical.moment ν 4 →
      ∃ w : OrderedWeakPair.{0} i γ ν δ, Driven w

theorem driven_tests (nz : ν ≠ 0) (nd : δ ≠ 0) (w : OrderedWeakPair.{v} i γ ν δ)
    (h : Driven w) (R : ℝ) {C : ℝ} (hc : 0 < C) :
    letI := w.m
    letI := w.pr
    ∃ u v : Paths.Field w.Ω,
      Paths.PathData w.P w.F (orderedAlpha i) ν w.U u ∧
      Paths.PathData w.P w.F (orderedAlpha i) δ w.Z v ∧
      ∀ a b : ℝ, b-a = 1 →
      clockTests w.P w.Z u v a b R (orderedAlpha i - orderedAlpha i*γ) (orderedAlpha i*γ) C := by
  letI := w.m
  letI := w.pr
  letI := w.ic
  letI := w.rc
  obtain ⟨u,v,hu,hv,eq⟩ := h
  obtain ⟨pa,pb⟩ := data_of_pair nz nd w u v hu hv
  exact ⟨u,v,pa,pb,fun a b _ =>
    tests_of_equations (sum_positive nd ν) eq hu.predictable pb a b R hc⟩

theorem driven_survival (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1) :
    ∃ R A : ℝ, 4 ≤ R ∧ 0 < A ∧ ∀ ν δ : FM, ν ≠ 0 → δ ≠ 0 →
      ∀ w : OrderedWeakPair.{v} i γ ν δ, Driven w →
        letI := w.m
        singleSurvival w.P w.Z δ R A := by
  let α := orderedAlpha i
  have ap : 0 < α := by
    unfold α
    cases i with
    | none => exact (by norm_num : (0:ℝ)<2)
    | some e => exact zero_lt_one.trans e.property.1
  have hj : 1 ≤ α*γ := by rw [mul_comm]; exact (div_le_iff₀ ap).mp hg.1
  have hd : 0 < α-α*γ := sub_pos.mpr (mul_lt_of_lt_one_right ap hg.2)
  obtain ⟨R,C,hr,hc,hp⟩ := choose_constants α γ
  refine ⟨R,survivalPrice (α-α*γ) (α*γ) C,hr,survival_price_pos _ _ hc,?_⟩
  intro ν δ nz nd w hw
  letI := w.m
  letI := w.pr
  letI := w.ic
  letI := w.rc
  obtain ⟨u,v,_,path,tests⟩ := driven_tests nz nd w hw R hc
  have lo := (w.lower.resolve_right (fun h => nz h.1)).2
  have poles := split_poles (Original.ordered_poles w.upper)
    (Original.ordered_poles lo) w.split
  exact excess_survival poles path hr hd hj hc hp.1
    (by rw [sub_add_cancel]; exact hp.2) tests

end SHEUnified.Group12.Increment
end

#print SHEUnified.Group12.Increment.ExcessCoupling
#print SHEUnified.Group12.Increment.Driven
#check @SHEUnified.Group12.Increment.driven_survival
#print axioms SHEUnified.Group12.Increment.driven_survival
