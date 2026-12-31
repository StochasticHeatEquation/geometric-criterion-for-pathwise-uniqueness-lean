import Unified.Theory05.WalshMask
import SheTheorem.NoiseRefinement

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}
namespace Noise
variable [IsProbabilityMeasure P]


def point (z : ℝ × Ω × ℝ) := (z.1,z.2.2)

theorem point_preserving (P : Measure Ω) [IsProbabilityMeasure P] :
    MeasurePreserving point (volume.prod (P.prod volume)) volume := by
  rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
  exact (MeasurePreserving.id volume).prod measurePreserving_snd

omit m in
theorem mask_point (A : NoiseSet) :
    zeroExtendField (mask A : Field Ω) =
      (point ⁻¹' A.carrier).indicator (fun _ => (1:ℝ)) := by
  funext z
  by_cases h : 0 ≤ z.1
  · rw [zeroExtendField,ite_eq_left h,mask,Real.coe_toNNReal _ h]
    by_cases hh : (z.1,z.2.2) ∈ A.carrier
    · rw [indicator_of_mem hh,indicator_of_mem (show z ∈ point ⁻¹' A.carrier from hh)]
      rfl
    rw [indicator_of_notMem hh,indicator_of_notMem (show z ∉ point ⁻¹' A.carrier from hh)]
  have hh : (z.1,z.2.2) ∉ A.carrier := fun hz => h (A.nonnegTime _ hz)
  simp [zeroExtendField,h,indicator,point,hh]

theorem global_mask (P : Measure Ω) [IsProbabilityMeasure P] (A : NoiseSet) :
    Global P (mask A) := by
  unfold Global
  rw [mask_point]
  have hp := point_preserving P
  apply memLp_indicator_const _ (hp.measurable A.measurable).nullMeasurableSet 1
  exact .inr (by rw [hp.measure_preimage A.measurable.nullMeasurableSet]; exact A.finiteVolume)

variable (W : WhiteNoise P F)

def raw (A : NoiseSet) := (W.secondMoment A).1.toLp (W.value A)
def obs (A : NoiseSet) := predictableIntegral W (mask_pred F A) (global_mask P A)

theorem toLp_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (h : MemLp f 2 μ) : ‖h.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  simp [hx,sq]

theorem norm_raw (A : NoiseSet) : ‖raw W A‖ ^ 2 = volume.real A.carrier := by
  rw [raw,toLp_sq,(W.secondMoment A).2]

theorem norm_obs (A : NoiseSet) : ‖obs W A‖ ^ 2 = volume.real A.carrier := by
  rw [obs,norm_predictableIntegral,toLp_sq,mask_point]
  have hp := point_preserving P
  have he (x : ℝ × Ω × ℝ) :
      ((point ⁻¹' A.carrier).indicator (fun _ => (1:ℝ)) x)^2 =
        (point ⁻¹' A.carrier).indicator (1 : ℝ × Ω × ℝ → ℝ) x := by
    by_cases h : point x ∈ A.carrier <;> simp [indicator,h]
  simp_rw [he]
  rw [integral_indicator_one (hp.measurable A.measurable),Measure.real,
    hp.measure_preimage A.measurable.nullMeasurableSet]
  rfl

theorem obs_add (A B C : NoiseSet) (hd : Disjoint A.carrier B.carrier)
    (he : C.carrier = A.carrier ∪ B.carrier) : obs W C = obs W A + obs W B := by
  unfold obs predictableIntegral
  rw [← map_add]
  apply congrArg (closureIntegral W)
  apply Subtype.ext
  simp only [Submodule.coe_add,← MemLp.toLp_add]
  apply MemLp.toLp_congr
  apply ae_of_all
  intro z
  simp only [mask_point,Pi.add_apply,he,indicator,mem_preimage,mem_union]
  have hn : point z ∈ A.carrier → point z ∉ B.carrier := fun h => disjoint_left.mp hd h
  split_ifs <;> simp_all

theorem obs_rectangle (D : SpatialCell) {s t : ℝ≥0} (hst : s ≤ t) :
    obs W (D.rectangle s t) = raw W (D.rectangle s t) := by
  let r := blockRep (P := P) hst (show MeasurableSet[F s] (univ : Set Ω) from MeasurableSet.univ) D
  have he : zeroExtendField (mask (D.rectangle s t)) =ᵐ[volume.prod (P.prod volume)]
      r.grid.productField r.data := by
    rw [mask_point,blockRep_field]
    have hx : point (Ω := Ω) ⁻¹' (D.rectangle s t).carrier = predictableBlock s t univ D := by
      ext z
      simp [mem_preimage,point,SpatialCell.rectangle,predictableBlock]
    rw [hx]
  rw [obs,predictableIntegral_grid W _ _ r he,raw,GridRep.value]
  apply MemLp.toLp_congr
  apply ae_of_all
  intro ω
  change (∑ _ : Fin 1, ∑ _ : Fin 1, (univ : Set Ω).indicator (fun _ => (1:ℝ)) ω * W.value (D.rectangle s t) ω) = _
  simp

#print axioms obs_rectangle
end Noise
end Theory05.Walsh
