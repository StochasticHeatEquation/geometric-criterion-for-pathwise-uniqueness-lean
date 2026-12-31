import Group12Main.SumPaths

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified Unified.Shift Unified.Resolve Unified.Local18 Unified.Local17.Physical
open SHEClosed.Actual.Regularity
open scoped NNReal ENNReal BoundedContinuousFunction
namespace SHEUnified.Group12.Branching
universe v w
variable {Ω : Type v} {Δ : Type w} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ} {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 m'}
    {X : Paths.Process Ω} {Y : Paths.Process Δ} {μ ν δ : FM}
    {u : Paths.Field Ω} {v : Paths.Field Δ} {p : Parameters} {a j q γ : ℝ} {i : Option Stable.Index}

theorem field_cost (hu : Paths.PredictableField F.predictable u) (q x : ℝ) :
    Measurable (fun z : ℝ × Ω => (u z.1.toNNReal z.2 x : ℝ≥0∞)^q) := by
  have pred : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) :=
    Measurable.mono hu (MeasurableSpace.prod_mono
      (predictable_le_ambient F) le_rfl) le_rfl
  have h : Measurable (fun z : ℝ × Ω => u z.1.toNNReal z.2 x) :=
    pred.comp ((measurable_fst.real_toNNReal.prodMk measurable_snd).prodMk measurable_const)
  exact (measurable_coe_nnreal_ennreal.comp h).pow_const q

theorem add_cost (hq : 0 ≤ q) (c d : ℝ≥0∞) :
    (c+d)^q ≤ (2:ℝ≥0∞)^q * (c^q+d^q) := by
  rcases le_total c d with h|h
  · have e : c+d ≤ 2*d := by rw [two_mul]; exact add_le_add_left h _
    refine (ENNReal.rpow_le_rpow e hq).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq]
    exact mul_le_mul_right le_add_self _
  · have e : c+d ≤ 2*c := by rw [two_mul]; exact add_le_add_right h _
    refine (ENNReal.rpow_le_rpow e hq).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq]
    exact mul_le_mul_right le_self_add _

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem sum_moments (hq : 0 ≤ q)
    (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField G.predictable v)
    (hx : UniformMoments P u q) (hy : UniformMoments Q v q) :
    UniformMoments (P.prod Q) (plusU u v) q := by
  intro T hT
  obtain ⟨A,hA,ea⟩ := hx T hT
  obtain ⟨B,hB,eb⟩ := hy T hT
  refine ⟨(2:ℝ≥0∞)^q * (A+B), ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hq (by norm_num)) (ENNReal.add_lt_top.mpr ⟨hA,hB⟩),?_⟩
  filter_upwards [ea,eb] with x ha hb
  let l := fun (s : ℝ) (ω : Ω) => (u s.toNNReal ω x : ℝ≥0∞)^q
  let r := fun (s : ℝ) (η : Δ) => (v s.toNNReal η x : ℝ≥0∞)^q
  have ml : Measurable (Function.uncurry l) := field_cost hu q x
  have mr : Measurable (Function.uncurry r) := field_cost hv q x
  have mL := Measurable.lintegral_prod_right (ν := P) (f := l) ml
  have mR := Measurable.lintegral_prod_right (ν := Q) (f := r) mr
  refine le_trans (b := ∫⁻ s in Ioc (0:ℝ) (T:ℝ),
      (2:ℝ≥0∞)^q * ((∫⁻ ω, l s ω ∂P)+(∫⁻ η, r s η ∂Q))) ?_ ?_
  · refine lintegral_mono fun s => ?_
    have ls : Measurable (l s) := ml.comp measurable_prodMk_left
    have rs : Measurable (r s) := mr.comp measurable_prodMk_left
    have lp : Measurable (fun z : Ω × Δ => l s z.1) := ls.comp measurable_fst
    have rp : Measurable (fun z : Ω × Δ => r s z.2) := rs.comp measurable_snd
    refine le_trans (b := ∫⁻ z, (2:ℝ≥0∞)^q * (l s z.1 + r s z.2) ∂P.prod Q) ?_ ?_
    · refine lintegral_mono fun z => ?_
      rw [plusU,ENNReal.coe_add]
      exact add_cost hq _ _
    rw [lintegral_const_mul _ (show Measurable (fun z : Ω × Δ => l s z.1 + r s z.2) from lp.add rp),lintegral_add_left lp]
    exact le_of_eq (congrArg (fun e => (2:ℝ≥0∞)^q * e)
      (congrArg₂ (· + ·) ((measurePreserving_fst (ν:=Q)).lintegral_comp ls)
        ((measurePreserving_snd (μ:=P)).lintegral_comp rs)))
  rw [lintegral_const_mul _ (show Measurable (fun s => (∫⁻ ω, l s ω ∂P)+(∫⁻ η, r s η ∂Q)) from mL.add mR),lintegral_add_left mL]
  exact mul_le_mul_right (add_le_add ha hb) _

end SHEUnified.Group12.Branching
end

#print axioms SHEUnified.Group12.Branching.sum_moments
