import Group12Main.Original
import Group12Main.Thermal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology NNReal ENNReal
open Unified.Local17 Unified.Local17.Physical Unified.Local18
namespace SHEUnified.Group12.Increment
universe v

open SHEUnified.Group12.Drift (occ_meas translated_heat)

variable {i : Option Stable.Index} {α γ R A L : ℝ} {ν δ : FM}

def unitBill (Q : Measure FM) (δ : FM) (R A : ℝ) : Prop :=
  ∀ a b : ℝ, b-a = 1 →
    Q.real {η | 0 < (η : Measure ℝ) (Icc a b)} ≤
      A * ∫ y, (∫ x in Ioo (a-4*R) (b+4*R), heatKernel 1 (y-x)) ∂(δ : Measure ℝ)

def radiusPrice (L R : ℝ) :=
  (1+8*R) * (Real.sqrt 4 * Real.exp (((L+1)+4*R)^2 / 2))

lemma pairing (δ : FM) {a b : ℝ} (hr : 0 ≤ R)
    (ha : -(L+1) ≤ a) (hb : b ≤ L+1) (hab : b-a = 1) :
    (∫ y, (∫ x in Ioo (a-4*R) (b+4*R), heatKernel 1 (y-x)) ∂δ.toMeasure) ≤
      radiusPrice L R * Unified.Local17.Physical.moment δ 4 := by
  rw [Unified.Local17.Physical.moment,← integral_const_mul]
  refine integral_mono_of_nonneg
    (ae_of_all _ fun _ => integral_nonneg fun _ => heatKernel_nonneg _ _)
    ((moment_int δ (by norm_num : (0:ℝ)<4)).const_mul _) ?_
  filter_upwards with y
  let c := (Real.sqrt 4 * Real.exp (((L+1)+4*R)^2 / 2)) * heatKernel 4 y
  refine le_trans (b := ∫ _x in Ioo (a-4*R) (b+4*R), c) ?_ ?_
  · refine setIntegral_mono_on (integrable_heatKernel_sub zero_lt_one y).integrableOn
      (integrable_const c) measurableSet_Ioo ?_
    rintro x ⟨hl,hu⟩
    exact envelope_four (abs_le.mpr ⟨by linarith,by linarith⟩) y
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo_of_le (by linarith),
    show b+4*R-(a-4*R)=1+8*R by linarith,radiusPrice,mul_assoc]

theorem bill_cover (hr : 0 ≤ R) (ha : 0 ≤ A) (L : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Q : Measure FM) [IsProbabilityMeasure Q] (δ : FM),
      unitBill Q δ R A → Q.real (Drift.occupied L) ≤ B * Unified.Local17.Physical.moment δ 4 := by
  classical
  let J := fun x : ℝ => Icc (x-1/2) (x+1/2)
  let E := fun x : ℝ => {η : FM | 0 < η.toMeasure (J x)}
  obtain ⟨T,sub,fin,cov⟩ := (isCompact_Icc (a := -L) (b := L)).finite_cover_balls
    (by norm_num : (0:ℝ) < 1/2)
  letI : Fintype T := fin.fintype
  refine ⟨∑ _x : T, A * radiusPrice L R,Finset.sum_nonneg fun _ _ => ?_,?_⟩
  · unfold radiusPrice
    positivity
  intro Q pr δ bill
  have incl : Drift.occupied L ⊆ ⋃ x : T, E x.val := by
    intro η hη
    have h : 0 < η.toMeasure (⋃ x : T, J x.val) := by
      refine lt_of_lt_of_le hη (measure_mono ?_)
      intro y hy
      obtain ⟨x,hx,hb⟩ := mem_iUnion₂.mp (cov hy)
      refine mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩
      rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hb
      exact ⟨by linarith [hb.1],by linarith [hb.2]⟩
    exact mem_iUnion.mpr (exists_measure_pos_of_not_measure_iUnion_null h.ne')
  rw [Finset.sum_mul]
  refine (measureReal_mono incl).trans ((measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum fun x _ => ?_))
  have h := sub x.property
  have len : x.val+1/2-(x.val-1/2)=1 := by ring
  rw [mul_assoc]
  exact (bill _ _ len).trans (mul_le_mul_of_nonneg_left
    (pairing δ hr (by linarith [h.1]) (by linarith [h.2]) len) ha)

lemma plus_nonzero (hd : δ ≠ 0) (ν : FM) : ν + δ ≠ 0 := by
  intro h
  apply hd
  apply Subtype.ext
  have l : (δ : Measure ℝ) ≤ (ν + δ : FM).toMeasure :=
    fun E => show δ.toMeasure E ≤ ν.toMeasure E + δ.toMeasure E from le_add_self
  rw [h] at l
  exact le_antisymm l (fun _ => bot_le)

/-- Exact reduction with no trigger on the lower-zero branch. -/
theorem zero_law (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (hd : δ ≠ 0) (w : OrderedWeakPair.{0} i γ 0 δ) :
    letI := w.m
    w.P.map (w.Z 1) = orderedKernel.{0} i hg 1 δ := by
  letI := w.m
  letI := w.pr
  letI := w.rc
  letI := w.ic
  have e : w.U = 0 := w.lower.elim (fun h => (h.1 rfl).elim) And.right
  have hx := w.upper
  rw [zero_add] at hx
  refine (Measure.map_congr ?_).trans (ordered_weak_law hg hd hx 1).2
  filter_upwards [w.split] with ω h
  change w.Z 1 ω = w.X 1 ω
  rw [h 1,e]
  exact (zero_add _).symm

/-- Exact handoff for the unit-time specialization of the difference
    estimate. The same pair works for every interval of length one. -/
def UnitWindows (i : Option Stable.Index) (γ : ℝ) : Prop :=
  ∃ R A : ℝ, 0 ≤ R ∧ 0 ≤ A ∧ ∀ ν δ : FM, ν ≠ 0 → δ ≠ 0 →
    Unified.Local17.Physical.moment δ 4 < 1 → Unified.Local17.Physical.moment δ 4 < Unified.Local17.Physical.moment ν 4 →
    ∃ w : OrderedWeakPair.{0} i γ ν δ,
      letI := w.m
      singleSurvival w.P w.Z δ R A

def DifferenceWindows (α γ : ℝ) : Prop :=
  ∀ i : Option Stable.Index, orderedAlpha i = α → UnitWindows i γ

/-- This costs no new coupling. It works for every ordered pair, even
    a common-noise pair and even when the lower start vanishes. -/
theorem unit_automatic (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ν δ : FM, δ ≠ 0 →
      (1 ≤ Unified.Local17.Physical.moment δ 4 ∨ Unified.Local17.Physical.moment ν 4 ≤ Unified.Local17.Physical.moment δ 4) →
      ∀ w : OrderedWeakPair.{0} i γ ν δ, originalWindow w 1 L ≤ C * Unified.Local17.Physical.moment δ 4 := by
  let K := orderedKernel.{0} i hg
  have actual := ordered_actual.{0} hg
  letI : ∀ t, IsMarkovKernel (K t) := atStart.markov (actual_states actual).1
  obtain ⟨D,S,pd,ps,z⟩ := Theory03.power_unit_survival actual
  obtain ⟨B,pb,bill⟩ := bill_cover (by linarith : 0 ≤ S) pd.le L
  refine ⟨max 1 (2*B),zero_le_one.trans (le_max_left ..),?_⟩
  intro ν δ nd easy w
  letI := w.m
  letI := w.pr
  letI := w.rc
  letI := w.ic
  let E : Set w.Ω := {ω | 0 < (w.Z 1 ω).toMeasure (Icc (-L) L)}
  change w.P.real E ≤ _
  rcases easy with large|small
  · have h := measureReal_mono (μ := w.P) (subset_univ E)
    rw [probReal_univ] at h
    exact h.trans (one_le_mul_of_one_le_of_one_le (le_max_left ..) large)
  obtain ⟨mX,law⟩ := ordered_weak_law hg (plus_nonzero nd ν) w.upper 1
  have sub : E ≤ᵐ[w.P] (w.X 1 ⁻¹' Drift.occupied L) := by
    filter_upwards [w.split] with ω h
    intro e
    change 0 < (w.X 1 ω).toMeasure (Icc (-L) L)
    rw [h 1]
    exact lt_of_lt_of_le e (show (w.Z 1 ω).toMeasure (Icc (-L) L) ≤
      (w.U 1 ω).toMeasure (Icc (-L) L) + (w.Z 1 ω).toMeasure (Icc (-L) L) from le_add_self)
  have le : w.P.real E ≤ w.P.real (w.X 1 ⁻¹' Drift.occupied L) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
  rw [← map_measureReal_apply mX (occ_meas L),law] at le
  have add : Unified.Local17.Physical.moment (ν+δ) 4 = Unified.Local17.Physical.moment ν 4 + Unified.Local17.Physical.moment δ 4 :=
    integral_add_measure (moment_int ν (by norm_num : (0:ℝ)<4))
      (moment_int δ (by norm_num : (0:ℝ)<4))
  refine (le.trans (bill _ _ (z (ν+δ)))).trans ?_
  rw [add]
  exact (mul_le_mul_of_nonneg_left (by linarith : Unified.Local17.Physical.moment ν 4 + Unified.Local17.Physical.moment δ 4 ≤ 2*Unified.Local17.Physical.moment δ 4)
    pb).trans (by
      rw [← mul_assoc,mul_comm B]
      exact mul_le_mul_of_nonneg_right (le_max_right ..) (tail_nonneg δ 4))

/-- Only strictly smaller, small positive increments need an upstream
    input. Constants and the chosen joint law work on the entire cover. -/
theorem unit_pair (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (windows : UnitWindows i γ) (L : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ν δ : FM, δ ≠ 0 →
      ∃ w : OrderedWeakPair.{0} i γ ν δ, originalWindow w 1 L ≤ B * Unified.Local17.Physical.moment δ 4 := by
  obtain ⟨R,A,pr,pa,choose⟩ := windows
  obtain ⟨B,pb,bill⟩ := bill_cover pr pa L
  obtain ⟨C,pc,auto⟩ := unit_automatic hg L
  refine ⟨max B C,pb.trans (le_max_left ..),?_⟩
  intro ν δ nd
  by_cases easy : 1 ≤ Unified.Local17.Physical.moment δ 4 ∨ Unified.Local17.Physical.moment ν 4 ≤ Unified.Local17.Physical.moment δ 4
  · let w := Theory09.ordered_power_weak_family hg ν δ nd
    exact ⟨w,(auto ν δ nd easy w).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (tail_nonneg δ 4))⟩
  have hard : Unified.Local17.Physical.moment δ 4 < 1 ∧ Unified.Local17.Physical.moment δ 4 < Unified.Local17.Physical.moment ν 4 :=
    ⟨lt_of_not_ge (fun q => easy (Or.inl q)),lt_of_not_ge (fun q => easy (Or.inr q))⟩
  have nz : ν ≠ 0 := by
    intro e
    have h := hard.2
    rw [e,Unified.Local17.Physical.moment_zero] at h
    exact h.not_ge (tail_nonneg δ 4)
  obtain ⟨w,hw⟩ := choose ν δ nz nd hard.1 hard.2
  letI := w.m
  letI := w.pr
  have mz : Measurable (w.Z 1) := (w.adapted 1).mono (w.F.le _) le_rfl
  letI : IsProbabilityMeasure (w.P.map (w.Z 1)) :=
    (Measure.isProbabilityMeasure_map_iff mz.aemeasurable).mpr inferInstance
  have h := bill _ δ hw
  rw [map_measureReal_apply mz (occ_meas L)] at h
  exact ⟨w,h.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (tail_nonneg δ 4))⟩

end SHEUnified.Group12.Increment
end

#check SHEUnified.Group12.Increment.unitBill
#print axioms SHEUnified.Group12.Increment.unitBill
#check SHEUnified.Group12.Increment.bill_cover
#print axioms SHEUnified.Group12.Increment.bill_cover
#check SHEUnified.Group12.Increment.zero_law
#print axioms SHEUnified.Group12.Increment.zero_law
#check SHEUnified.Group12.Increment.UnitWindows
#print axioms SHEUnified.Group12.Increment.UnitWindows
#check SHEUnified.Group12.Increment.DifferenceWindows
#print axioms SHEUnified.Group12.Increment.DifferenceWindows
#check SHEUnified.Group12.Increment.unit_automatic
#print axioms SHEUnified.Group12.Increment.unit_automatic
#check SHEUnified.Group12.Increment.unit_pair
#print axioms SHEUnified.Group12.Increment.unit_pair
