import L14Increment.Conditional
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}

namespace Shuffle
variable (S : Shuffle a F) (D : MarkedPRM a P F)

open Resolve
variable {ι : Type*} (A : ι → Window a)

def bill : List ι → Point → ℝ
  | [] => 0
  | i::l => (A i).carrier.indicator 1 + bill l

lemma bill_info (l : List ι) : Measurable (bill A l) ∧ (∀ z, 0 ≤ bill A l z) ∧
    (∃ b, ∀ z, ‖bill A l z‖ ≤ b) ∧
    (∃ C : Window a, ∀ z, z ∉ C.carrier → bill A l z = 0) := by
  induction l with
  | nil => exact ⟨measurable_const,fun _ => le_rfl,⟨0,fun _ => norm_zero.le⟩,
      ⟨⟨∅,MeasurableSet.empty,by simp⟩,fun _ _ => rfl⟩⟩
  | cons i l ih =>
    obtain ⟨hm,hp,⟨b,hb⟩,C,hc⟩ := ih
    rw [bill]
    refine ⟨(measurable_const.indicator (A i).measurable).add hm,
      fun z => add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (hp z),
      ⟨1+b,fun z => (norm_add_le _ _).trans (add_le_add ?_ (hb z))⟩,
      ⟨⟨(A i).carrier ∪ C.carrier,(A i).measurable.union C.measurable,
        ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨(A i).finite,C.finite⟩)
          (measure_union_le _ _)⟩,?_⟩⟩
    · change ‖(A i).carrier.indicator (1 : Point → ℝ) z‖ ≤ 1
      by_cases hz : z ∈ (A i).carrier <;> simp [hz]
    · intro z hz
      rw [Pi.add_apply,indicator_of_notMem (fun h => hz (Or.inl h)),
        hc _ (fun h => hz (Or.inr h)),add_zero]

lemma bill_zero {s : ℝ≥0} (h : ∀ i, ∀ z ∈ (A i).carrier, s < z.1)
    {z : Point} (hz : z.1 ≤ s) (l : List ι) : bill A l z = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [bill,Pi.add_apply,ih,add_zero,indicator_of_notMem (fun e => hz.not_gt (h i _ e))]

def encode (N : Measure Point) : Cube ι :=
  fun i => ⟨Real.exp (-N.real (A i).carrier),(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg)⟩

lemma bill_code (N : Measure Point) (h : ∀ i, N (A i).carrier ≠ ∞) (l : List ι) :
    Integrable (bill A l) N ∧ monomial l (encode A N) = Real.exp (-(∫ z, bill A l z ∂N)) := by
  induction l with
  | nil => simp [bill,monomial]
  | cons i l ih =>
    have hi : Integrable ((A i).carrier.indicator (1 : Point → ℝ)) N :=
      (integrable_indicator_iff (A i).measurable).mpr (integrableOn_const (h i) (C:=(1:ℝ)))
    rw [bill]
    refine ⟨hi.add ih.1,?_⟩
    change Real.exp (-N.real (A i).carrier) * monomial l (encode A N) = _
    simp only [Pi.add_apply]
    rw [ih.2,← Real.exp_add,integral_add hi ih.1,integral_indicator_one (A i).measurable,neg_add]

variable [F.IsComplete P]

theorem sample_meas (l : List ι) (t : ℝ≥0) :
    Measurable (sample D S (bill A l) t) := by
  obtain ⟨mg,_,⟨b,hb⟩,C,hc⟩ := bill_info A l
  have hm := ((D.value_adapted (S.simple mg hb C hc) t).mono (F.le _) le_rfl).add_const
    (∫ z in Laplace.before t, bill A l z ∂intensity a)
  convert hm using 1
  funext ω
  rw [S.raw_value D mg,raw]
  exact (sub_add_cancel _ _).symm

theorem encode_meas : Measurable (fun ω => encode A (S.measure D ω)) :=
  measurable_pi_iff.mpr fun i =>
    ((S.measurable D (A i).measurable).ennreal_toReal.neg.exp).subtype_mk

theorem cut_limit [Countable ι] (l : List ι) (B : Set Ω) :
    Tendsto (fun n : ℕ => ∫ ω in B, Real.exp (-sample D S (bill A l) n ω) ∂P) atTop
      (𝓝 (∫ ω in B, monomial l (encode A (S.measure D ω)) ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (S.sample_meas D A l n).neg.exp.aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) ?_
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (integral_nonneg (bill_info A l).2.1)
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr fun i => S.finite D (A i))] with ω hw
  obtain ⟨hi,he⟩ := bill_code A (S.measure D ω) hw l
  have u : (⋃ n : ℕ, Laplace.before n) = univ := by
    exact eq_univ_of_forall fun x => mem_iUnion.mpr (exists_nat_ge x.1)
  have mono : Monotone (fun n : ℕ => Laplace.before n) :=
    fun i j h z hp => le_trans (show z.1 ≤ (i:ℝ≥0) from hp) (Nat.cast_le.mpr h)
  have ht := tendsto_setIntegral_of_monotone (μ:=S.measure D ω)
    (fun n : ℕ => Laplace.before_meas n) mono hi.integrableOn
  rw [u,setIntegral_univ] at ht
  rw [he]
  exact ht.neg.rexp

theorem code_law [Countable ι] {s : ℝ≥0} {B : Set Ω} (hB : MeasurableSet[F s] B)
    (start : s = 0 ∨ ∀ i, ∀ z ∈ (A i).carrier, s < z.1) :
    (P.restrict B).map (fun ω => encode A (S.measure D ω)) =
    (P.restrict B).map (fun ω => encode A ((unchanged a F).measure D ω)) := by
  apply cube_ext
  intro l
  rw [integral_map (S.encode_meas D A).aemeasurable (monomial l).continuous.aestronglyMeasurable,
    integral_map ((unchanged a F).encode_meas D A).aemeasurable
      (monomial l).continuous.aestronglyMeasurable]
  refine tendsto_nhds_unique_of_eventuallyEq (S.cut_limit D A l B)
    ((unchanged a F).cut_limit D A l B) ?_
  obtain ⟨mg,nn,⟨b,hb⟩,C,hc⟩ := bill_info A l
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop s)] with n hn
  exact S.sample_eq D mg hb C hc nn hn hB (start.imp_right fun h _ hz => bill_zero A h hz l)

end Shuffle

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Shuffle.bill_code
#print axioms SHEUnified.L14Increment.Shuffle.cut_limit
#print axioms SHEUnified.L14Increment.Shuffle.code_law
