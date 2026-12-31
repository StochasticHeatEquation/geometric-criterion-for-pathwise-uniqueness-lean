import Unified.Theory10.Limits

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F) (B : Window a)

def capMeasure : Measure Ω := P[|absent D B]

instance cap_probability : IsProbabilityMeasure (capMeasure D B) :=
  cond_isProbabilityMeasure (absent_pos D B).ne'

theorem cap_le : capMeasure D B ≤ (P (absent D B))⁻¹ • P := by
  intro S
  rw [capMeasure,cond_apply (absent_meas D B),smul_apply,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (measure_mono inter_subset_right) (by positivity)

theorem cap_prod_le :
    (capMeasure D B).prod (intensity a) ≤ (P (absent D B))⁻¹ • P.prod (intensity a) := by
  rw [← Measure.prod_smul_left]
  exact Measure.prod_mono (cap_le D B) le_rfl

def switchOutput : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 (capMeasure D B) :=
  Lp.LpToLpOfMeasureLeSMul (ENNReal.inv_ne_top.mpr (absent_pos D B).ne') (cap_le D B)

def switchInput : Lp ℝ 2 (P.prod (intensity a)) →L[ℝ]
    Lp ℝ 2 ((capMeasure D B).prod (intensity a)) :=
  Lp.LpToLpOfMeasureLeSMul (ENNReal.inv_ne_top.mpr (absent_pos D B).ne') (cap_prod_le D B)

theorem output_ae (x : Lp ℝ 2 P) : ⇑(switchOutput D B x) =ᵐ[capMeasure D B] x :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ x

theorem input_ae (x : Lp ℝ 2 (P.prod (intensity a))) :
    ⇑(switchInput D B x) =ᵐ[(capMeasure D B).prod (intensity a)] x :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ x

theorem input_block (b : Block a F) :
    switchInput D B (b.fieldClass P) = b.fieldClass (capMeasure D B) := by
  have ha := Measure.absolutelyContinuous_of_le_smul (cap_prod_le D B)
  apply Lp.ext
  refine (input_ae D B _).trans ?_
  unfold Block.fieldClass
  exact (ha.ae_eq indicatorConstLp_coeFn).trans indicatorConstLp_coeFn.symm

private theorem early_cross {s : ℝ≥0} {S : Set Ω} (hs : MeasurableSet[F s] S)
    (A C : Window a) (ha : ∀ p ∈ A.carrier, p.1 ≤ s)
    (hc : ∀ p ∈ C.carrier, s < p.1) (hbc : Disjoint B.carrier C.carrier) :
    (∫ ω in S, D.compensated A ω * D.compensated C ω ∂capMeasure D B) = 0 := by
  let Q := capMeasure D B
  let X := S.indicator (D.compensated A)
  let Y := fun n : ℕ => (n : ℝ) - (intensity a).real C.carrier
  have hx : Measurable[F s] X :=
    ((show Measurable (fun n : ℕ => (n : ℝ) - (intensity a).real A.carrier)
      from .of_discrete).comp (D.past s A ha)).indicator hs
  have hmap : Q.map (D.count C) = P.map (D.count C) := by
    ext V hv
    rw [Measure.map_apply (D.measurable C) hv,Measure.map_apply (D.measurable C) hv]
    have e := retained D B s (fun _ : Unit => C) (fun _ => hc) (fun _ => hbc)
      (S := univ) MeasurableSet.univ (measurable_pi_apply () hv)
    change Q (univ ∩ D.count C ⁻¹' V) = Q univ * P (D.count C ⁻¹' V) at e
    simpa using e
  have hi : IndepFun X (D.count C) Q := by
    apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro U V hu hv
    have e := retained D B s (fun _ : Unit => C) (fun _ => hc) (fun _ => hbc)
      (hx hu) (measurable_pi_apply () hv)
    rw [← Measure.map_apply (D.measurable C) hv,hmap,Measure.map_apply (D.measurable C) hv]
    exact e
  have hy : Measurable Y := .of_discrete
  have hz : (∫ ω, Y (D.count C ω) ∂Q) = 0 := by
    rw [← integral_map (D.measurable C).aemeasurable hy.aestronglyMeasurable,
      hmap,integral_map (D.measurable C).aemeasurable hy.aestronglyMeasurable]
    exact D.centered C
  have h : IndepFun X (D.compensated C) Q := hi.comp measurable_id hy
  have e := h.integral_fun_mul_eq_mul_integral
    (hx.mono (F.le _) le_rfl).aestronglyMeasurable (hy.comp (D.measurable C)).aestronglyMeasurable
  change (∫ ω, D.compensated C ω ∂Q) = 0 at hz
  rw [hz,mul_zero] at e
  simpa only [X,← indicator_mul_left,integral_indicator (F.le s _ hs)] using e

theorem mixed_covariance {s : ℝ≥0} {S : Set Ω} (hs : MeasurableSet[F s] S)
    (A C : Window a) (hc : ∀ p ∈ C.carrier, s < p.1)
    (hba : Disjoint B.carrier A.carrier) (hbc : Disjoint B.carrier C.carrier) :
    (∫ ω in S, D.compensated A ω * D.compensated C ω ∂capMeasure D B) =
      (capMeasure D B).real S * (intensity a).real (A.carrier ∩ C.carrier) := by
  let U := A.take {p | p.1 ≤ s} (measurable_fst measurableSet_Iic)
  let V := A.take {p | s < p.1} (measurable_fst measurableSet_Ioi)
  have hu := early_cross D B hs U C (fun _ h => h.2) hc hbc
  have hv := conditional_covariance D B s V C (fun _ h => h.2) hc
    (hba.mono_right inter_subset_left) hbc hs
  have eq : V.carrier ∩ C.carrier = A.carrier ∩ C.carrier := by
    ext p
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hc p h.2⟩,h.2⟩⟩
  rw [eq] at hv
  have hd : Disjoint U.carrier V.carrier :=
    disjoint_left.mpr fun p l u => (not_lt_of_ge (show p.1 ≤ s from l.2)) u.2
  have he : A.carrier = U.carrier ∪ V.carrier := by
    ext p
    exact ⟨fun h => (le_or_gt p.1 s).imp (And.intro h) (And.intro h),
      fun h => h.elim And.left And.left⟩
  have mem (W : Window a) : MemLp (D.compensated W) 2 (capMeasure D B) :=
    (D.compensated_memLp W).of_measure_le_smul (ENNReal.inv_ne_top.mpr (absent_pos D B).ne')
      (cap_le D B)
  change (∫ ω in S, D.compensated V ω * D.compensated C ω ∂capMeasure D B) =
    (capMeasure D B).real S * _ at hv
  have hi (W : Window a) : IntegrableOn (fun ω => D.compensated W ω * D.compensated C ω)
      S (capMeasure D B) := ((mem W).integrable_mul (mem C)).integrableOn
  rw [← hv,← zero_add (∫ ω in S, D.compensated V ω * D.compensated C ω ∂capMeasure D B),
    ← hu,← integral_add (hi U) (hi V)]
  apply integral_congr_ae
  have ac := Measure.absolutelyContinuous_of_le_smul (cap_le D B)
  filter_upwards [ae_restrict_of_ae (ac.ae_le (D.split A U V hd he))] with ω h
  rw [h,Pi.add_apply,add_mul]

theorem retained_gram (b c : Block a F) :
    ⟪switchOutput D B ((keep B b).incrementClass D),
      switchOutput D B ((keep B c).incrementClass D)⟫ =
    ⟪(keep B b).fieldClass (capMeasure D B),(keep B c).fieldClass (capMeasure D B)⟫ := by
  have dis (d : Block a F) : Disjoint B.carrier (keep B d).cell.carrier :=
    disjoint_left.mpr fun _ h k => k.2 h
  have inc (d : Block a F) : ⇑(switchOutput D B (d.incrementClass D)) =ᵐ[capMeasure D B]
      d.increment D := (output_ae D B _).trans
    ((Measure.absolutelyContinuous_of_le_smul (cap_le D B)).ae_eq (d.increment_memLp D).coeFn_toLp)
  unfold Block.fieldClass
  rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one _ _
    (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top (measure_ne_top _ _) (keep B b).cell.finite)
    (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top (measure_ne_top _ _) (keep B c).cell.finite),
    prod_inter_prod, measureReal_prod_prod,L2.inner_def]
  trans ∫ ω, (keep B b).increment D ω * (keep B c).increment D ω ∂capMeasure D B
  · apply integral_congr_ae
    filter_upwards [inc (keep B b),inc (keep B c)] with ω h k
    simp [h,k,mul_comm]
  simp_rw [Block.increment,← inter_indicator_mul,integral_indicator
    ((keep B b).event_meas.inter (keep B c).event_meas)]
  rcases le_total (keep B b).start (keep B c).start with h|h
  · exact mixed_covariance D B ((F.mono h _ (keep B b).known).inter (keep B c).known)
      _ _ (keep B c).after (dis b) (dis c)
  · simp_rw [mul_comm (D.compensated (keep B b).cell _) (D.compensated (keep B c).cell _),
      inter_comm (keep B b).cell.carrier]
    exact mixed_covariance D B ((keep B b).known.inter (F.mono h _ (keep B c).known))
      _ _ (keep B b).after (dis c) (dis b)

end Unified.Theory10
#print axioms Unified.Theory10.retained_gram
