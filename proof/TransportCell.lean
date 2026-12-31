import VectorSign

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

variable {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 l} {V : WhiteNoise Q G}
    {M : Model (sites n)} {Y : ℝ≥0 → Λ → State (sites n)}
    {R : ℝ≥0 → NoiseRecord → State (sites n)}

theorem equal_white_ae (W : WhiteNoise P F) (V : WhiteNoise Q G)
    {p : NoiseRecord → Prop} (hp : MeasurableSet {w | p w}) (h : ∀ᵐ z ∂Q, p (totalWhite V z)) :
    ∀ᵐ ω ∂P, p (totalWhite W ω) := by
  apply (ae_map_iff (total_meas W).aemeasurable hp).mp
  rw [total_law W V]
  exact (ae_map_iff (total_meas V).aemeasurable hp).mpr h

theorem move_limit (W : WhiteNoise P F) (V : WhiteNoise Q G)
    {f : ℕ → NoiseRecord → ℝ} {g : NoiseRecord → ℝ}
    (hf : ∀ k, Measurable (f k)) (hg : Measurable g)
    (hl : TendstoInMeasure Q (fun k => f k ∘ totalWhite V) atTop (g ∘ totalWhite V)) :
    TendstoInMeasure P (fun k => f k ∘ totalWhite W) atTop (g ∘ totalWhite W) := by
  rw [tendstoInMeasure_iff_dist] at *
  intro ε hε
  refine (hl ε hε).congr' (Eventually.of_forall fun k => ?_)
  have hm : MeasurableSet {w | ε ≤ dist (f k w) (g w)} :=
    measurableSet_le measurable_const ((hf k).dist hg)
  exact (Measure.map_apply (total_meas V) hm).symm.trans ((congrArg
    (fun μ : Measure NoiseRecord => μ {w | ε ≤ dist (f k w) (g w)}) (total_law V W)).trans
      (Measure.map_apply (total_meas W) hm))

def onRecord (M : Model (sites n)) (i : sites n) (s : ℝ≥0) (w : NoiseRecord) :=
  w (DotCM.Cells.cell M i 0 s) / Real.sqrt M.l

theorem ito_record (W : WhiteNoise P F) (M : Model (sites n))
    {X : ℝ≥0 → Ω → State (sites n)}
    (h : ∀ᵐ ω ∂P, ∀ s, X s ω = R s (totalWhite W ω))
    (i : sites n) (k : ℕ) (t : ℝ≥0) :
    (itoApprox (cellNoise M.l M.e M.b R i) (onRecord M i) k t ∘ totalWhite W) =ᵐ[P]
      itoApprox (cellNoise M.l M.e M.b X i) (brownian W M i) k t := by
  filter_upwards [h,brownian_ae W M i t,ae_all_iff.mpr (fun j => brownian_ae W M i (meshTime k j))]
    with ω e ht he
  have z (s) : onRecord M i s (totalWhite W ω) =
      W.value (DotCM.Cells.cell M i 0 s) ω / Real.sqrt M.l := rfl
  simp only [Function.comp_apply,itoApprox,leftSum,meshValues,meshChange,Pi.sub_apply,
    cellNoise,e,z,ht,he]

theorem transfer_integral (W : WhiteNoise P F) (V : WhiteNoise Q G)
    (hm : ∀ s, Measurable (R s)) (hc : ∀ w i, Continuous (fun s => R s w i))
    (he : ∀ᵐ z ∂Q, ∀ s, Y s z = R s (totalWhite V z))
    (d : GaussianGridSolution Q G (brownian V M) M.l M.e M.b 0 Y)
    (i : sites n) :
    IsBrownianIntegral P (brownian W M i)
      (cellNoise M.l M.e M.b (fun s ω => R s (totalWhite W ω)) i)
      (fun t ω => cellResidual M.l M.e M.b 0 (fun s ω => R s (totalWhite W ω)) t ω i) := by
  intro t
  obtain ⟨L,hL⟩ := M.lip
  have hx (s) : Measurable (cellNoise M.l M.e M.b R i s) :=
    measurable_const.mul (hL.continuous.measurable.comp ((measurable_pi_apply i).comp (hm s)))
  have hz (s) : Measurable (onRecord M i s) := (measurable_pi_apply _).div_const _
  have hr : (fun z => cellResidual M.l M.e M.b 0 Y t z i) =ᵐ[Q]
      ((fun w => cellResidual M.l M.e M.b 0 R t w i) ∘ totalWhite V) := by
    filter_upwards [he] with z e
    simp only [Function.comp_apply,cellResidual,e]
  have hh := (d.equation i t).congr (fun k => (ito_record V M he i k t).symm) hr
  have h := move_limit W V (fun k => DotCM.Cells.Cross.ito_meas hx hz k t)
    (residual_meas M i t hm hc) hh
  exact h.congr_left (fun k => ito_record W M (R := R)
    (ae_of_all _ fun _ _ => rfl) i k t)

theorem transfer_adapted [F.IsComplete P] [G.IsComplete Q]
    (W : WhiteNoise P F) (V : WhiteNoise Q G)
    (hm : ∀ s, Measurable (R s)) (he : ∀ᵐ z ∂Q, ∀ s, Y s z = R s (totalWhite V z))
    (ha : ∀ j t, Measurable[aug Q (V.rawFiltration t)] (fun z => Y t z j))
    (i : sites n) : Adapted F (fun s ω => R s (totalWhite W ω) i) := by
  have : Q.IsComplete := Filtration.IsComplete.isComplete_measure G
  intro t
  obtain ⟨f,mf,hf⟩ := standard_factor ((left_meas t).comp (total_meas V))
    ((ha i t).mono (aug_mono (raw_left V t)) le_rfl)
  have e : ∀ᵐ ω ∂P, R t (totalWhite W ω) i = f (leftRecord t (totalWhite W ω)) := by
    apply equal_white_ae W V (p := fun w => R t w i = f (leftRecord t w))
      (measurableSet_eq_fun ((measurable_pi_apply i).comp (hm t)) (mf.comp (left_meas t)))
    filter_upwards [he,hf] with z a b
    exact (congrFun (a t) i).symm.trans b
  exact (aug_meas (mf.comp (left_known W t)) e).mono (aug_filter F t) le_rfl

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.transfer_integral
#print axioms Unified.Theory12.DC30.transfer_integral
#check Unified.Theory12.DC30.transfer_adapted
#print axioms Unified.Theory12.DC30.transfer_adapted
