import Unified.Theory10.Source

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)
open SheTheorem Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv
variable {u v c : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}
variable {L : ℝ} (A : Heat) (hc : Multiplier F U c L) [F.IsComplete P] [F.IsRightContinuous]
    {G : Ω → ℝ × ℝ → ℝ}
variable {φ : ℝ → ℝ} {B : ℝ} {f : ℝ≥0 × ℝ → ℝ}
variable {q : Ω × ℝ≥0 × ℝ → ℝ}

theorem box_strict (S : ℝ≥0) :
    ∀ᵐ p ∂box S univ, p.1 < S := by
  filter_upwards [ae_restrict_of_ae (s := Ioc 0 S ×ˢ (univ : Set ℝ)) (skip_time S),
    ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hn hp
  exact lt_of_le_of_ne hp.1.2 hn

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem source_product (hS : S ≤ T) (hq : Density F P T q) :
    ∀ᵐ ω ∂P, Integrable (fun z : (ℝ≥0 × ℝ) × ℝ =>
      q (ω,z.1) * heatKernel ((S:ℝ) - z.1.1) (z.1.2 - z.2)) ((box S univ).prod volume) := by
  have hk : Measurable (fun z : (ℝ≥0 × ℝ) × ℝ =>
      heatKernel ((S:ℝ) - z.1.1) (z.1.2 - z.2)) := by
    unfold heatKernel
    apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) _ measurable_const
    fun_prop
  filter_upwards [hq.mass] with ω hw
  have hm : Measurable (fun z : (ℝ≥0 × ℝ) × ℝ => q (ω,z.1)) :=
    hq.meas.comp (measurable_const.prodMk measurable_fst)
  refine (integrable_prod_iff (μ := box S univ) (ν := (volume : Measure ℝ))
    (f := fun z : (ℝ≥0 × ℝ) × ℝ => q (ω,z.1) * heatKernel ((S:ℝ) - z.1.1) (z.1.2 - z.2))
    (hm.mul hk).aestronglyMeasurable).mpr ?_
  constructor
  · filter_upwards [box_strict S] with p hp
    exact (integrable_heatKernel_sub (sub_pos.mpr (NNReal.coe_lt_coe.mpr hp)) p.2).const_mul (q (ω,p))
  refine (hw.mono_measure (box_mono hS univ)).norm.congr ?_
  filter_upwards [box_strict S] with p hp
  simp only [norm_mul,Real.norm_of_nonneg (heatKernel_nonneg _ _),integral_const_mul,
    integral_heatKernel_sub (sub_pos.mpr (NNReal.coe_lt_coe.mpr hp)),mul_one]

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem density_duality (hS : S ≤ T) (hq : Density F P T q)
    (hφ : Measurable φ) (hB : ∀ x, ‖φ x‖ ≤ B) :
    ∀ᵐ ω ∂P, Integrable (fun x => sourceFlow q ω (S,x) * φ x) ∧
      sourceRead S (heatTest S φ) q ω = ∫ x, sourceFlow q ω (S,x) * φ x := by
  filter_upwards [source_product hS hq] with ω hw
  have hi := hw.mul_bdd (hφ.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun z => hB z.2)
  simp only [sourceFlow,Real.toNNReal_coe,← integral_mul_const]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_integral_swap (f := fun (z : ℝ≥0 × ℝ) x =>
    q (ω,z) * heatKernel ((S:ℝ) - z.1) (z.2-x) * φ x) hi]
  apply integral_congr_ae
  filter_upwards [box_strict S] with p hp
  simp only [heatTest,ite_eq_right hp.ne,backwardTest,mul_assoc,integral_const_mul]

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem impulse_duality {n : ℕ} (I : Inserts F n) (S : ℝ≥0)
    (hφ : Measurable φ) (hB : ∀ x, ‖φ x‖ ≤ B) (ω : Ω) :
    impulseRead S I (impulseTest (heatTest S φ)) ω =
      (∑ i, if I.time i ω < (S : WithTop ℝ≥0) then
        ∫ x, impulseFlow (I.time i ω) (I.mass i ω) (S,x) * φ x else 0) +
      ∑ i, if I.time i ω = (S : WithTop ℝ≥0) then ∫ y, φ y ∂(I.mass i ω).toMeasure else 0 := by
  rw [impulse_now]
  apply congrArg (· + _)
  apply Finset.sum_congr rfl
  intro i _
  split
  · next hi =>
      have he : (I.time i ω).untopA < S := by
        rw [← WithTop.coe_lt_coe,WithTop.untopA_eq_untop (ne_of_lt (hi.trans (WithTop.coe_lt_top S))),
          WithTop.coe_untop]
        exact hi
      exact massRead_heat he hφ hB _
  exact rfl

end Unified.Theory10
