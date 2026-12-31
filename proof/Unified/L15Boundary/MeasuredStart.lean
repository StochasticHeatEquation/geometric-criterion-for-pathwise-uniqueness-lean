import Unified.L15Boundary.ExitProfile

/-! Time-zero data for the displayed success-transfer lemma. The
measurable version of the increment is obtained from the two observed
starts even when the chosen exit representative has no measurability
assertion. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local16.Strong
open Unified.Local17.Physical (variation)
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.PairFive.Restart
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u
open SHEUnified.PairFive.Repair

theorem total_meas : Measurable total :=
  ((Measure.measurable_coe MeasurableSet.univ).comp
    (show Measurable (fun ν : State => ν.toMeasure) from measurable_subtypeVal)).ennreal_toReal

def Seed (x k a b A h : ℝ) (upper low : State) (π : Measure ℝ) (m₀ : ℝ) : Prop :=
  0 < m₀ ∧ b*h^a ≤ m₀ ∧ m₀ ≤ A*h^a ∧ IsProbabilityMeasure π ∧
  upper.toMeasure = low.toMeasure + ENNReal.ofReal m₀ • π ∧
  fourth 0 (centered x π) ≤ ENNReal.ofReal (A*h^2) ∧
  ∀ l : ℝ, h ≤ l → l ≤ 1 →
    (∫ y, heatKernel (100*l) (0-y) ∂centered x low.toMeasure) ≤ A*l^k

theorem centered_meas (x : ℝ) : Measurable (centered x) := by
  have m : Measurable (fun y : ℝ => y-x) := measurable_id.sub measurable_const
  apply Measure.measurable_of_measurable_coe
  intro S hs
  simp only [centered,Measure.map_apply m hs]
  exact Measure.measurable_coe (m hs)

theorem Seed.center {x k a b A h m₀ : ℝ} {up lo : State} {π : Measure ℝ}
    (s : Seed x k a b A h up lo π m₀) :
    IsProbabilityMeasure (centered x π) ∧
    centered x up.toMeasure = centered x lo.toMeasure + ENNReal.ofReal m₀ • centered x π := by
  have m : Measurable (fun y : ℝ => y-x) := measurable_id.sub measurable_const
  have pr := s.2.2.2.1
  have eq := s.2.2.2.2.1
  constructor
  · constructor
    rw [centered,Measure.map_apply m MeasurableSet.univ,preimage_univ]
    exact pr.measure_univ
  · ext S hs
    simp only [centered,Measure.map_apply m hs,eq,Measure.add_apply,
      Measure.smul_apply,smul_eq_mul]

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K A h b k : ℝ}
    {X : Paths.Process Ω} {θ η : Ω → Ω} {δ : Ω → State}
    {d : Trial P F q H a K A h} {E : Type} [MeasurableSpace E]
    {N : Ω → E} {ρ : Measure E} {f : Reader E} {μ : State}

def MeasuredStart (d : Trial P F q H a K A h) (X : Paths.Process Ω) (θ η : Ω → Ω)
    (k b : ℝ) : Prop :=
  let upper := exitAt d.cut X d.t θ
  let low := exitAt d.cut X d.t η
  let m₀ := gapAt d.cut X d.t θ η 0
  ∃ π : Ω → Measure ℝ, Measurable[F d.t] π ∧ Measurable[F d.t] low ∧
    Measurable[F d.t] upper ∧ Measurable[F d.t] m₀ ∧
    (∀ w, w ∉ d.cut → m₀ w = 0 ∧ ∀ v,
      afterCut d.cut X d.t θ v w = 0 ∧ afterCut d.cut X d.t η v w = 0) ∧
    ∀ᵐ w ∂P.restrict d.cut, Seed d.x k a b A h (upper w) (low w) (π w) (m₀ w)

set_option maxHeartbeats 1800000 in
theorem ExitData.measured (exit : ExitData d X θ η δ b)
    (hb : 0 < b) (hh : 0 < h)
    (profile : ∀ᵐ w ∂P.restrict d.cut, Profile d.x k A h (δ w) (X d.t (η w)))
    (joint : OrderedRestart P F d.t d.cut μ X θ η N ρ f) :
    MeasuredStart d X θ η k b := by
  let up := exitAt d.cut X d.t θ
  let lo := exitAt d.cut X d.t η
  let π := fun w => normalizeExit (variation (up w) (lo w))
  have mu : Measurable[F d.t] up := joint.start.fst
  have ml : Measurable[F d.t] lo := joint.start.snd
  have mv : Measurable[F d.t] (fun w => variation (up w) (lo w)) :=
    @Local18.Focus.variationMeas Ω (F d.t) up lo mu ml
  have mm : Measurable[F d.t] (gapAt d.cut X d.t θ η 0) := by
    unfold gapAt
    simp only [afterCut_zero]
    exact (total_meas.comp mu).sub (total_meas.comp ml)
  refine ⟨π,normalizeExit_meas.comp mv,ml,mu,mm,?_,?_⟩
  · intro w outside
    refine ⟨?_,fun v => ⟨afterCut_off outside v,afterCut_off outside v⟩⟩
    simp only [gapAt,afterCut_off outside,sub_self]
  · filter_upwards [exit.difference,exit.size,profile,ae_restrict_mem (F.le d.t _ d.mc)]
      with w hd hs hp hw
    have ue : up w = lo w + δ w := by
      simp only [up,lo,exitAt,indicator_of_mem hw,hd]
    have le : lo w = X d.t (η w) := indicator_of_mem hw _
    have pe : π w = normalizeExit (δ w) := by
      dsimp only [π]
      rw [ue,variation_sum]
    have me : gapAt d.cut X d.t θ η 0 w = total (δ w) := by
      simp only [gapAt,afterCut_zero]
      change total (up w) - total (lo w) = _
      rw [ue,total_add,add_sub_cancel_left]
    have pos := (mul_pos hb (Real.rpow_pos_of_pos hh a)).trans_le hs.1
    obtain ⟨pr,scaled,four⟩ := normalized_exit pos hp.1
    change Seed d.x k a b A h (up w) (lo w) (π w) (gapAt d.cut X d.t θ η 0 w)
    rw [me,pe,ue,le]
    refine ⟨pos,hs.1,hs.2,pr,?_,four,?_⟩
    · rw [FiniteMeasure.toMeasure_add,← scaled]
    · intro l hl h1
      rw [centered_heat _ _ (hh.trans_le hl)]
      exact hp.2 l hl h1

end SHEUnified.PairFive.Restart
