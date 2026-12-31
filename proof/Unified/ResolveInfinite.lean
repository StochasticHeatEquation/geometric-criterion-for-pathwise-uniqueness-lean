import Unified.ResolveOccupBase
import Unified.ResolveConditionSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Infinite discounted Laplace trajectories. We use a jointly measurable path
version only to define the random variable under the integral. -/
open MeasureTheory Set Filter Real
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Resolve
open Shift Occup

def total {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Paths.Process Ω)
    (f : Probe) (l : ℝ) :=
  ∫ s in Ioi (0:ℝ), exp (-l*s) * (∫ ω, f.test (X s.toNNReal ω) ∂P)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a l : ℝ} {ξ : Ω → State} {X : Paths.Process Ω}
    {u : Paths.Field Ω}

namespace Infinite
private lemma exp_bound (hl : 1 ≤ l) (t : ℝ) {g : ℝ → ℝ}
    (hn : ∀ s, 0 ≤ g s) (hb : ∀ s, g s ≤ exp (-l*s)) :
    (∫ s in Ioi t, g s) ∈ Icc 0 (exp (-l*t)/l) := by
  have hneg := neg_neg_of_pos (zero_lt_one.trans_le hl)
  refine ⟨integral_nonneg hn, (integral_mono_of_nonneg (ae_of_all _ hn)
    (integrableOn_exp_mul_Ioi hneg t) (ae_of_all _ hb)).trans_eq ?_⟩
  rw [integral_exp_mul_Ioi hneg,neg_div_neg_eq]

private lemma unit_bound (hl : 1 ≤ l) {g : ℝ → ℝ}
    (hn : ∀ s, 0 ≤ g s) (hb : ∀ s, g s ≤ exp (-l*s)) :
    (∫ s in Ioi (0:ℝ), g s) ∈ Icc 0 1 := by
  have h := exp_bound hl 0 hn hb
  simp only [mul_zero,exp_zero] at h
  exact ⟨h.1,h.2.trans ((div_le_self zero_le_one hl))⟩

lemma kernel_bound (f : Probe) (s : ℝ) :
    0 ≤ exp (-l*s) * (∫ ω, f.test (X s.toNNReal ω) ∂P) ∧
    exp (-l*s) * (∫ ω, f.test (X s.toNNReal ω) ∂P) ≤ exp (-l*s) := by
  refine ⟨mul_nonneg (exp_pos _).le (integral_nonneg fun _ => f.positive _),
    mul_le_of_le_one_right (exp_pos _).le ?_⟩
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ => f.positive _)
    (integrable_const (1:ℝ)) (ae_of_all _ fun _ => f.bound _)).trans_eq (by simp)

omit [IsProbabilityMeasure P] in
def discount (P : Measure Ω) (X : Paths.Process Ω) (f : Probe) (l : ℝ) (p : ℝ × Ω) :=
  exp (-l*p.1) * f.test (Occup.read P X p)

omit [IsProbabilityMeasure P] in
lemma discount_meas (h : RandomPaths P F a ξ X u) (f : Probe) (l : ℝ) :
    Measurable (discount P X f l) :=
  (measurable_const.mul measurable_fst).exp.mul (f.measurable.comp (meas_read h))

omit [IsProbabilityMeasure P] in
lemma discount_int (h : RandomPaths P F a ξ X u) (f : Probe) (hl : 1 ≤ l)
    (Q : Measure Ω) [IsFiniteMeasure Q] :
    Integrable (discount P X f l) ((volume.restrict (Ioi (0:ℝ))).prod Q) := by
  have hi : Integrable (fun s : ℝ => exp (-l*s)) (volume.restrict (Ioi (0:ℝ))) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos (zero_lt_one.trans_le hl)) _
  refine (hi.comp_fst Q).mono' (discount_meas h f l).aestronglyMeasurable ?_
  filter_upwards with p
  rw [discount,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_of_le_one_right (exp_pos _).le (f.norm_bound _)

omit [IsProbabilityMeasure P] in
lemma discount_eq (h : RandomPaths P F a ξ X u) (f : Probe) (l : ℝ)
    (Q : Measure Ω) (hq : Q ≪ P) (s : ℝ) :
    exp (-l*s) * (∫ ω, f.test (X s.toNNReal ω) ∂Q) = ∫ ω, discount P X f l (s,ω) ∂Q := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hq.ae_le (version_spec h).2] with ω he
  simp only [discount,Occup.read,he]

end Infinite
open Unified.Resolve.Infinite

theorem total_tail (h : RandomPaths P F a ξ X u) (f : Probe) (hl : 1 ≤ l) (T : ℝ≥0) :
    total P X f l - f.result (occupation P X T l) ∈ Icc 0 (exp (-l*T)/l) := by
  have hi : IntegrableOn (fun s : ℝ => exp (-l*s) * (∫ ω, f.test (X s.toNNReal ω) ∂P))
      (Ioi (0:ℝ)) := by
    simp_rw [discount_eq h f l P (Measure.AbsolutelyContinuous.refl _)]
    exact (discount_int h f hl P).integral_prod_left
  erw [total, occupation_result h, ← Ioc_union_Ioi_eq_Ioi T.2,
    setIntegral_union (show Disjoint (Ioc (0:ℝ) (T:ℝ)) (Ioi (T:ℝ)) from disjoint_left.mpr fun _ hx hy => not_lt.mpr hx.2 hy)
      measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
      (hi.mono_set (Ioi_subset_Ioi T.2)),add_sub_cancel_left]
  exact exp_bound hl _ (fun s => (kernel_bound f s).1) (fun s => (kernel_bound f s).2)

theorem total_bounds (h : RandomPaths P F a ξ X u) (f : Probe) (hl : 1 ≤ l) :
    total P X f l ∈ Icc 0 1 := by
  have ht := total_tail h f hl 0
  rw [occupation_result h,NNReal.coe_zero,Ioc_self,setIntegral_empty,sub_zero,
    mul_zero,exp_zero] at ht
  exact ⟨ht.1,ht.2.trans (div_le_self zero_le_one hl)⟩

theorem occupancy_mass (h : RandomPaths P F a ξ X u) (hl : 1 ≤ l) (T : ℝ≥0) :
    (occupation P X T l).real univ ≤ 1 := by
  have he := (sub_nonneg.mp (total_tail h Probe.zero hl T).1).trans (total_bounds h Probe.zero hl).2
  simpa [Probe.result,Probe.test,Probe.zero,Gaussian.pair] using he

theorem total_trajectory (h : RandomPaths P F a ξ X u) (f : Probe) (hl : 1 ≤ l) :
    ∃ L : Ω → ℝ, Measurable L ∧ (∀ ω, L ω ∈ Icc 0 1) ∧
      (∀ B : Set Ω, MeasurableSet B →
        (∫ s in Ioi (0:ℝ), exp (-l*s) * ∫ ω in B, f.test (X s.toNNReal ω) ∂P) =
          ∫ ω in B, L ω ∂P) ∧
      (∀ {B : Set Ω} (hB : MeasurableSet[F 0] B) (hp : P B ≠ 0),
        total (conditioned hB hp) (fun t ω => X t ω.val) f l =
          (∫ ω in B, L ω ∂P)/P.real B) := by
  let L := fun ω => ∫ s in Ioi (0:ℝ), discount P X f l (s,ω)
  have hm : Measurable L :=
    (discount_meas h f l).stronglyMeasurable.integral_prod_left'.measurable
  have he (B : Set Ω) :
      (∫ s in Ioi (0:ℝ), exp (-l*s) * ∫ ω in B, f.test (X s.toNNReal ω) ∂P) =
        ∫ ω in B, L ω ∂P := by
    simp_rw [discount_eq h f l (P.restrict B) (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)]
    exact integral_integral_swap (discount_int h f hl (P.restrict B))
  refine ⟨L,hm,?_,fun B _ => he B,?_⟩
  · intro ω
    exact unit_bound hl (fun s => mul_nonneg (exp_pos _).le (f.positive _))
      (fun s => mul_le_of_le_one_right (exp_pos _).le (f.bound _))
  intro B hB hp
  rw [total,← he B,← integral_div]
  apply integral_congr_ae
  filter_upwards with s
  have hx : Measurable (X s.toNNReal) := (h.adapted _).mono (F.le _) le_rfl
  have hh := conditioned_map hB hp hx
  have hh' := congrArg (fun Q => ∫ μ, f.test μ ∂Q) hh
  rw [integral_map (show Measurable (fun ω : B => X s.toNNReal ω.val) from hx.comp measurable_subtypeVal).aemeasurable f.measurable.aestronglyMeasurable,
    integral_map hx.aemeasurable f.measurable.aestronglyMeasurable,
    ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul] at hh'
  rw [hh',Measure.real]
  ring

end Unified.Resolve
#print axioms Unified.Resolve.total_bounds
#print axioms Unified.Resolve.total_tail
#print axioms Unified.Resolve.occupancy_mass
#print axioms Unified.Resolve.total_trajectory
