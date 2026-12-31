import K3Cost
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Stable Unified.Theory10 Group13.Band Unified.Local19
open scoped NNReal ENNReal InnerProductSpace
namespace SHEUnified.K3.Cut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {a : Index} {T d : ℝ≥0} {f : AbsorptionSign.Test}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {H : ℝ≥0 → Ω → ℝ → E} {ι : Type*} [Countable ι]

open Tail

theorem pred_usual (F : Filtration ℝ≥0 m) (Q : Measure Ω) :
    F.predictable ≤ (usual F Q).predictable := by
  apply measurableSpace_le_predictable_of_measurableSet
  · intro S hS
    exact measurableSet_predictable_singleton_bot_prod (original_le F Q 0 S hS)
  · intro i S hS
    exact measurableSet_predictable_Ioi_prod (original_le F Q i S hS)

theorem meas_window (ph : Pred F H) (T : ℝ≥0) (w : Ω) :
    Measurable (fun p : XT => window 0 T H p.1 w p.2) := by
  have mh := Measurable.mono ph (MeasurableSpace.prod_mono
    (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl
  exact Measurable.ite (measurable_fst measurableSet_Ioc)
    (mh.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)) measurable_const

theorem inner_cost (v : E) {w : Ω} (hi : Integrable (cost f d T H w) (base 0 d)) :
    Integrable (fun p => ⟪v,cost f d T H w p⟫_ℝ) (base 0 d) := by
  exact (innerSL ℝ v).integrable_comp hi

theorem one_debt (a : Index) (hd : 0 < d) (sf : HasCompactSupport (⇑f))
    (nf : ∀ x, 0 ≤ f x) (ph : Pred F H) (v : E) {w : Ω}
    (hi : Integrable (cost f d T H w) (base 0 d)) :
    let B := remove a 0 d hd f.continuous sf nf
    let g := fun p : Point =>
      markedSlice (fun _ s y => ⟪v,H s w y⟫_ℝ) 0 T univ (w,p)
    IntegrableOn g B.carrier (intensity a) ∧
      debt B g T = ⟪v,∫ p, cost f d T H w p ∂base 0 d⟫_ℝ := by
  intro B g
  let U := fun q : XT => ⟪v,window 0 T H q.1 w q.2⟫_ℝ
  have mu : Measurable U := (innerSL ℝ v).continuous.measurable.comp (meas_window ph T w)
  have e : (fun p : XT => (f p.2 / (d:ℝ)) • U p) =
      (fun p => ⟪v,cost f d T H w p⟫_ℝ) := by
    funext p
    rw [cost,inner_smul_right]
    rfl
  have iu := e.symm ▸ inner_cost v hi
  obtain ⟨i,h⟩ := band_compensator a 0 d hd f.continuous sf nf U mu iu
  have ev : g =ᵐ[(intensity a).restrict B.carrier]
      fun p => p.2.2 • U (p.1,p.2.1) := by
    filter_upwards [ae_restrict_mem B.measurable] with p hp
    have h : 1 < invHeight a d (f p.2.1) * p.2.2 := hp.2
    have nn : 0 ≤ invHeight a d (f p.2.1) := by
      have := sub_pos.mpr a.property.1
      have := coefficient_pos a
      have := nf p.2.1
      unfold invHeight
      positivity
    have z : 0 ≤ p.2.2 := le_of_not_gt fun hz =>
      (zero_lt_one.trans h).not_ge (mul_nonpos_of_nonneg_of_nonpos nn hz.le)
    by_cases ht : 0 < p.1 ∧ p.1 ≤ T <;>
      simp [g,markedSlice,indicator,U,window,ht,max_eq_left z,mul_comm]
  refine ⟨i.integrable.congr ev.symm,?_⟩
  have et : debt B g T = ∫ p in B.carrier, g p ∂intensity a := by
    rw [debt,← integral_indicator (show MeasurableSet {p : Point | p.1 ≤ T} from measurable_fst measurableSet_Iic)]
    apply integral_congr_ae
    filter_upwards with p
    by_cases ht : p.1 ≤ T
    · exact indicator_of_mem (show p ∈ {p : Point | p.1 ≤ T} from ht) _
    simp [ht,g,markedSlice,indicator]
  rw [et,integral_congr_ae ev,h,e,integral_inner hi]
#print axioms one_debt
#print axioms pred_usual
end SHEUnified.K3.Cut