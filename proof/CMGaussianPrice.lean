import CMGaussianUniform

/-! Exponential moment of the actual normalized Gaussian cell
conditional on the initial filtration. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)
    {A : Type*} [MeasurableSpace A] {g : Ω → A}

def cellVariable (B : NoiseSet) := unitCoord B ∘ totalWhite W

theorem unit_distribution (B : NoiseSet) (hB : 0 < volume.real B.carrier) :
    HasLaw (cellVariable W B) (gaussianReal 0 1) P := by
  have hm : Measurable (cellVariable W B) := (unit_meas B).comp (total_meas W)
  obtain ⟨v,hv,he⟩ := W.gaussian 1 (fun _ => B) (fun _ => (Real.sqrt (volume.real B.carrier))⁻¹)
  simp only [Fin.sum_univ_one,inter_self] at hv he
  have e : v = 1 := by
    apply NNReal.eq
    rw [hv,← mul_inv,← pow_two,Real.sq_sqrt hB.le,inv_mul_cancel₀ hB.ne',NNReal.coe_one]
  rw [e] at he
  refine ⟨hm.aemeasurable,?_⟩
  convert he using 2
  funext ω
  exact div_eq_inv_mul _ _

def cellPrice (B : NoiseSet) (t : ℝ) (ω : Ω) :=
  Real.exp (t * (cellVariable W B ω - 1/2))

def gaussianPrice (t : ℝ) := Real.exp (t^2/2 - t/2)

theorem cellPrice_eq (B : NoiseSet) (t : ℝ) : cellPrice W B t =
    fun ω => Real.exp (t * cellVariable W B ω) * Real.exp (-(t/2)) := by
  funext ω
  rw [cellPrice,← Real.exp_add]
  ring_nf

theorem price_integrable (B : NoiseSet) (hB : 0 < volume.real B.carrier) (t : ℝ) :
    Integrable (cellPrice W B t) P := by
  have h := unit_distribution W B hB
  rw [cellPrice_eq]
  have he : Integrable (fun x => Real.exp (t * x)) (P.map (cellVariable W B)) := by
    rw [h.map_eq]
    exact integrable_exp_mul_gaussianReal t
  exact (he.comp_aemeasurable h.aemeasurable).mul_const _

theorem price_cond (B : NoiseSet) (hB : 0 < volume.real B.carrier)
    (hs : ∀ z ∈ B.carrier, (0:ℝ) < z.1) (t : ℝ) :
    P[cellPrice W B t | F 0] =ᵐ[P] fun _ => gaussianPrice t := by
  have hm : Measurable[futureNoise W.value 0] (W.value B) :=
    Measurable.of_comap_le (le_iSup (fun A : {A : NoiseSet // ∀ p ∈ A.carrier, ((0:ℝ≥0):ℝ) < p.1} =>
      MeasurableSpace.comap (W.value A.val) inferInstance) ⟨B,hs⟩)
  have hg : Measurable[futureNoise W.value 0] (cellPrice W B t) :=
    (measurable_const.mul ((hm.div_const _).sub_const _)).exp
  have hc := condExp_indep_eq (white_future_le W 0) (F.le 0)
    hg.stronglyMeasurable (W.future 0).symm
  have hi : (∫ ω, cellPrice W B t ω ∂P) = gaussianPrice t := by
    rw [cellPrice_eq,integral_mul_const]
    change mgf (cellVariable W B) P t * _ = _
    rw [mgf_gaussianReal (unit_distribution W B hB),← Real.exp_add,gaussianPrice,NNReal.coe_one]
    ring_nf
  exact hc.trans (Eventually.of_forall fun _ => hi)

end DotCM.Mix
#check @DotCM.Mix.unit_distribution
#print axioms DotCM.Mix.unit_distribution
#check @DotCM.Mix.cellPrice_eq
#print axioms DotCM.Mix.cellPrice_eq
#check @DotCM.Mix.price_integrable
#print axioms DotCM.Mix.price_integrable
#check @DotCM.Mix.price_cond
#print axioms DotCM.Mix.price_cond
