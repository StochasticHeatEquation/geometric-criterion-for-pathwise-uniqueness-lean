import Unified.Theory09.CashLimit

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09
open ProbabilityTheory

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {M Q B : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0} {K : ℝ}

theorem factor_martingale [F.IsComplete P] (hq : Martingale Q F P) (hb : StronglyAdapted F B)
    (hz : M 0 = 0) (h : ∀ᵐ ω ∂P, ∃ p : ℝ → ℝ,
      FactorPath p (fun r => Q r.toNNReal ω) K ∧
      (∀ r : ℝ, B r.toNNReal ω = multiplier p r) ∧
      (∀ t : ℝ≥0, M t ω = B t ω * Q t ω - B 0 ω * Q 0 ω -
        ∫ r in Ioc (0:ℝ) t, Q r.toNNReal ω * (multiplier p r * p r))) :
    Martingale M F P := by
  have hB (s : ℝ≥0) : MemLp (B s) 2 P := by
    refine MemLp.of_bound ((hb s).mono (F.le s)).aestronglyMeasurable (Real.exp K) ?_
    filter_upwards [h] with ω hw
    obtain ⟨p,hp,he,_⟩ := hw
    have e := he s
    rw [Real.toNNReal_coe] at e
    rw [Real.norm_eq_abs,e]
    exact factor_le hp _
  have hQ (s : ℝ≥0) : MemLp (Q s) 2 P := by
    refine MemLp.of_bound ((hq.1 s).mono (F.le s)).aestronglyMeasurable (Real.exp K) ?_
    filter_upwards [h] with ω hw
    obtain ⟨p,hp,_⟩ := hw
    simpa only [Real.norm_eq_abs,Real.toNNReal_coe] using hp.q s s.2
  refine cash_limit (K := factorBudget K) hq hb hB hQ hz ?_
  intro s t hst
  filter_upwards [h] with ω hw
  obtain ⟨p,hp,he,hm⟩ := hw
  let q := fun x : ℝ => Q x.toNNReal ω
  have hc (n) : cells (cashCell B Q) n s t ω =
      cells (gainCell (multiplier p) q) n s t := by
    rw [cells_eval]
    congr 1
    funext l r
    simp only [cashCell,Pi.mul_apply,Pi.sub_apply,he,gainCell,q]
  simp_rw [hc]
  refine ⟨?_,fun n => gain_bound hp s.2 (NNReal.coe_le_coe.mpr hst) n⟩
  have hi : IntegrableOn (fun x => q x * (multiplier p x * p x)) (Ioc (0:ℝ) (t:ℝ)) := by
    have hlim : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) (t:ℝ)),
        Tendsto (fun n => q (rightNode n 0 t x) * (multiplier p x * p x))
          atTop (𝓝 (q x * (multiplier p x * p x))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact ((hp.rc x hx.1.le).comp (rightNode_tendsto hx)).mul_const _
    refine ((hp.int t).abs.const_mul (Real.exp K * Real.exp K)).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop (fun n =>
        (step_int n (factor_int hp t) (Q := q) (fun x hx => hp.q x hx.1.le)).aestronglyMeasurable)
          hlim) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,hlim] with x hx he'
    exact le_of_tendsto he'.norm (.of_forall fun n => gain_majorant hp le_rfl hx n)
  have et (x : ℝ≥0) : B x ω = multiplier p x := by
    simpa only [Real.toNNReal_coe] using he x
  have e : M t ω - M s ω = multiplier p t * q t - multiplier p s * q s -
      ∫ x in Ioc (s:ℝ) t, q x * (multiplier p x * p x) := by
    rw [hm t,hm s,et t,et s]
    have hh := split_int s.2 (NNReal.coe_le_coe.mpr hst) hi
    simp only [q,Real.toNNReal_coe] at hh ⊢
    rw [hh]
    exact (show ∀ a b c d e : ℝ, a - c - (d+e) - (b-c-d) = a-b-e by intros; ring) _ _ _ _ _
  rw [e]
  exact gain_limit hp s.2 (NNReal.coe_le_coe.mpr hst)

end Unified.Theory09
