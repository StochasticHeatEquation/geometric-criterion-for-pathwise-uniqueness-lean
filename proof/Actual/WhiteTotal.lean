import Actual.GaussianExistence
import Actual.StableExistence
import Mathlib.MeasureTheory.Constructions.Projective
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace
variable [IsProbabilityMeasure P] (W : WhiteNoise P F)
    {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {J : Filtration ℝ≥0 l} (V : WhiteNoise Q J)

abbrev NoiseRecord := NoiseSet → ℝ
def totalWhite (ω : Ω) : NoiseRecord := fun A => W.value A ω
theorem total_meas : Measurable (totalWhite W) := Measurable.of_eval W.measurable

theorem white_linear {I : Type} [Fintype I] (A : I → NoiseSet) (c : I → ℝ) :
    P.map (fun ω => ∑ i, c i * W.value (A i) ω) =
      Q.map (fun ω => ∑ i, c i * V.value (A i) ω) := by
  let e := Fintype.equivFin I
  obtain ⟨a,ha,h⟩ := W.gaussian _ (A ∘ e.symm) (c ∘ e.symm)
  obtain ⟨b,hb,g⟩ := V.gaussian _ (A ∘ e.symm) (c ∘ e.symm)
  have he : a = b := NNReal.eq (ha.trans hb.symm)
  rw [he] at h
  have hf (X : I → ℝ) : (∑ i, c i * X i) =
      ∑ j, c (e.symm j) * X (e.symm j) := (e.symm.sum_comp (fun i => c i * X i)).symm
  exact (congrArg (fun f => P.map f)
    (funext fun ω => hf (fun i => W.value (A i) ω))).trans ((h.trans g.symm).trans
      (congrArg (fun f => Q.map f) (funext fun ω => hf (fun i => V.value (A i) ω))).symm)

theorem white_vector {I : Type} [Fintype I] (A : I → NoiseSet) :
    P.map (fun ω i => W.value (A i) ω) = Q.map (fun ω i => V.value (A i) ω) := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable (Measurable.of_eval fun i => W.measurable (A i)),
    Measure.map_map L.continuous.measurable (Measurable.of_eval fun i => V.measurable (A i))]
  let b := Pi.basisFun ℝ I
  have he (X : I → ℝ) : L X = ∑ i, L (b i) * X i := by
    calc
      _ = L (∑ i, X i • b i) := by rw [show (∑ i, X i • b i) = X by simpa [b] using b.sum_repr X]
      _ = _ := by simp [map_sum,mul_comm]
  rw [show ⇑L = (fun X : I → ℝ => ∑ i, L (b i) * X i) from funext he]
  simp only [Function.comp_def]
  rw [white_linear W V A]

theorem total_law : P.map (totalWhite W) = Q.map (totalWhite V) := by
  refine IsProjectiveLimit.unique (α:=fun _ : NoiseSet => ℝ)
    (P:=fun I => (P.map (totalWhite W)).map I.restrict) (fun _ => rfl) ?_
  intro I
  dsimp only
  rw [Measure.map_map I.measurable_restrict (total_meas V),Measure.map_map I.measurable_restrict (total_meas W)]
  exact white_vector V W (fun i : I => i.val)

end SHEClosed.Actual.Tight
