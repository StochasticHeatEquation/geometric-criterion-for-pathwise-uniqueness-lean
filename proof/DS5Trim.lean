import Unified.L15Boundary.CutWeights
import DS5UseLower
import DS5LimitTransfer

/-! Pass from the two native noise restrictions to a measurable bijection
    without changing either law, including on nonstandard sample spaces. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Grid
set_option maxHeartbeats 1400000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {q H a K A h k b R c C U V : ℝ}
  {p n : Trial P F q H a K A h} {X : Paths.Process Ω} {θ η : Ω → Ω} {δ : Ω → State}
  {E : Type} [MeasurableSpace E] {N : Ω → E} {μ : State} {r : ℝ≥0}
  {S T : Set Ω} {L : ℝ≥0}

structure Domains (P : Measure Ω) (θ : Ω → Ω) (S T : Set Ω) where
  left : Set Ω
  right : Set Ω
  ml : MeasurableSet left
  mr : MeasurableSet right
  sl : left ⊆ S
  sr : right ⊆ T
  el : left =ᵐ[P] S
  er : right =ᵐ[P] T
  bij : BijOn θ left right

theorem trim (sw : Swap P F r N S T θ η) (maps : MapsTo θ S T) :
    Nonempty (Domains P θ S T) := by
  have ms := F.le r _ sw.forward.cut
  have mt := F.le r _ sw.image
  obtain ⟨G,hg,mg,ng⟩ := exists_measurable_superset_of_null (ae_iff.mp sw.left)
  obtain ⟨D,hd,md,nd⟩ := exists_measurable_superset_of_null (ae_iff.mp sw.right)
  let B := S \ G
  let A := T \ D
  have mb : MeasurableSet B := ms.diff mg
  have ma : MeasurableSet A := mt.diff md
  have lb : ∀ x ∈ B, η (θ x) = x := fun x hx => by
    by_contra h; exact hx.2 (hg h)
  have ra : ∀ y ∈ A, θ (η y) = y := fun y hy => by
    by_contra h; exact hy.2 (hd h)
  have g : ∀ᵐ x ∂P.restrict S, x ∈ B := by
    have o : ∀ᵐ x ∂P.restrict S, x ∉ G := by simpa [ae_iff] using ng
    exact (ae_restrict_mem ms).and o
  have d : ∀ᵐ x ∂P.restrict T, x ∈ A := by
    have o : ∀ᵐ x ∂P.restrict T, x ∉ D := by simpa [ae_iff] using nd
    exact (ae_restrict_mem mt).and o
  have fwd : ∀ᵐ x ∂P.restrict S, θ x ∈ A := by
    have hh : ∀ᵐ y ∂P, y ∈ T → y ∈ A := (ae_restrict_iff' mt).mp d
    filter_upwards [sw.forward.move.pull (p := fun y => y ∈ T → y ∈ A) hh,
      ae_restrict_mem ms] with x hx h
    exact hx (maps h)
  let B' := B ∩ θ ⁻¹' A
  let A' := A ∩ η ⁻¹' B
  have bs : B' ⊆ S := fun x hx => hx.1.1
  have at' : A' ⊆ T := fun x hx => hx.1.1
  refine ⟨B',A',mb.inter (sw.map ma),ma.inter (sw.inv mb),bs,at',?_,?_,?_,?_,?_⟩
  · filter_upwards [(ae_restrict_iff' ms).mp (g.and fwd)] with x hx
    exact ⟨fun a => bs a,hx⟩
  · filter_upwards [(ae_restrict_iff' mt).mp (d.and (sw.pull (p := fun x => x ∈ B) g))]
      with x hx
    exact ⟨fun a => at' a,hx⟩
  · intro x hx
    exact ⟨hx.2,show η (θ x) ∈ B by rw [lb x hx.1]; exact hx.1⟩
  · intro x hx y hy eq
    exact (lb x hx.1).symm.trans ((congrArg η eq).trans (lb y hy.1))
  · intro y hy
    exact ⟨η y,⟨hy.2,show θ (η y) ∈ A by rw [ra y hy.1]; exact hy.1⟩,ra y hy.1⟩

theorem density_of_bound {ν : Measure Ω} [IsFiniteMeasure ν]
    (dom : ν ≤ (L : ℝ≥0∞) • P) (mt : MeasurableSet T) (ht : ∀ᵐ x ∂ν, x ∈ T) :
    ∃ g : Ω → ℝ, Measurable g ∧ (∀ᵐ x ∂P, g x ∈ Icc 0 (L:ℝ)) ∧
      (∀ᵐ x ∂P, x ∉ T → g x = 0) ∧ ν = P.withDensity (fun x => ENNReal.ofReal (g x)) := by
  have ac : ν ≪ P := by
    intro B hb
    apply nonpos_iff_eq_zero.mp
    exact (dom B).trans (by simp [smul_apply,hb])
  have upper : ν.rnDeriv P ≤ᵐ[P] fun _ => (L:ℝ≥0∞) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (ν.measurable_rnDeriv P)
      fun B _ _ => ?_
    rw [setLIntegral_const]
    exact (Measure.setLIntegral_rnDeriv_le B).trans (dom B)
  let g := T.indicator (fun x => (ν.rnDeriv P x).toReal)
  refine ⟨g,((ν.measurable_rnDeriv P).ennreal_toReal.indicator mt),?_,
    ae_of_all _ (fun x hx => indicator_of_notMem hx _),?_⟩
  · filter_upwards [upper] with x hx
    by_cases h : x ∈ T
    · rw [show g x = _ from indicator_of_mem h _]
      exact ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ENNReal.coe_ne_top hx⟩
    · simp [g,h]
  · have eq : (fun x => ENNReal.ofReal (g x)) =ᵐ[P] T.indicator (ν.rnDeriv P) := by
      filter_upwards [upper] with x hx
      by_cases h : x ∈ T
      · simp [g,h,ENNReal.ofReal_toReal (ne_of_lt (hx.trans_lt ENNReal.coe_lt_top))]
      · simp [g,h]
    rw [withDensity_congr_ae eq,withDensity_indicator mt,← restrict_withDensity mt,
      Measure.withDensity_rnDeriv_eq _ _ ac,Measure.restrict_eq_self_of_ae_mem ht]

#print axioms trim
#print axioms density_of_bound
end DS5.Grid
