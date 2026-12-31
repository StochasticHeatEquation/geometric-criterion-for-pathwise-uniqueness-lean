import DS5Gaussian
import Actual.Augment

/-! Derive the Cameron--Martin density for the single normalized box
    direction by integrating its independent standard normal coordinate. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open SHEClosed.Actual.Tight (aug aug_indep le_aug)
open scoped NNReal ENNReal
namespace DS5.Gauss
set_option maxHeartbeats 1900000
abbrev standard := gaussianReal 0 1
def ratio (x : ℝ) := ENNReal.ofReal (exp (x - 1/2))

theorem ratio_meas : Measurable ratio :=
  (measurable_id.sub measurable_const).exp.ennreal_ofReal

theorem shifted_standard :
    standard.map (fun x => x+1) = standard.withDensity ratio := by
  rw [standard,gaussianReal_map_add_const,zero_add,
    gaussianReal_of_var_ne_zero _ one_ne_zero,gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul volume (measurable_gaussianPDF 0 1) ratio_meas]
  congr 1
  funext x
  rw [Pi.mul_apply,gaussianPDF,gaussianPDF,ratio,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
  unfold gaussianPDFReal
  rw [mul_assoc _ (exp _) (exp _),← exp_add]
  simp only [NNReal.coe_one]
  congr 3
  ring

variable {Ξ : Type*} [d : MeasurableSpace Ξ]
def translate (p : Ξ × ℝ) := (p.1,p.2+1)
theorem translate_meas : Measurable (translate (Ξ:=Ξ)) :=
  measurable_fst.prodMk (measurable_snd.add measurable_const)

theorem density_product (Q : Measure Ξ) [IsProbabilityMeasure Q] :
    (Q.prod standard).map translate =
      (Q.prod standard).withDensity (fun z => ratio z.2) := by
  change (Q.prod standard).map (Prod.map id (fun x => x+1)) = _
  rw [← Measure.map_prod_map Q standard measurable_id (show Measurable (fun x : ℝ => x+1) from measurable_id.add measurable_const),
    Measure.map_id,shifted_standard,prod_withDensity_right ratio_meas]

theorem product_shift (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ξ × ℝ)))
    (past : F 0 ≤ aug (Q.prod standard) (MeasurableSpace.comap Prod.fst d)) :
    Shift (Q.prod standard) (F 0) Prod.snd translate := by
  have h : IndepFun (Prod.fst : Ξ × ℝ → Ξ) Prod.snd (Q.prod standard) :=
    indepFun_prod measurable_id measurable_id
  have ac : QuasiMeasurePreserving translate (Q.prod standard) (Q.prod standard) := by
    refine ⟨translate_meas.aemeasurable,?_⟩
    rw [density_product]
    exact withDensity_absolutelyContinuous _ _
  refine ⟨measurable_snd,⟨measurable_snd.aemeasurable,?_⟩,
    indep_of_indep_of_le (aug_indep h.symm) (le_aug _ _) past,translate_meas,?_,
    density_product Q⟩
  · rw [Measure.map_snd_prod,measure_univ,one_smul]
  · intro A ha
    obtain ⟨_,⟨B,_,rfl⟩,he⟩ := past _ ha
    exact (ac.preimage_ae_eq he).trans he.symm

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Ω → Ξ} {X : Ω → ℝ}

theorem pair_map (hy : Measurable Y) (hx : Measurable X)
    (h : HasLaw X standard P) (hi : IndepFun Y X P) :
    P.map (fun ω => (Y ω,X ω)) = (P.map Y).prod standard := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map hy.aemeasurable hx.aemeasurable).mp hi,h.map_eq]

theorem tilted_pair (hy : Measurable Y) (hx : Measurable X)
    (h : HasLaw X standard P) (hi : IndepFun Y X P) :
    P.map (fun ω => (Y ω,X ω+1)) =
      (P.withDensity (fun ω => ratio (X ω))).map (fun ω => (Y ω,X ω)) := by
  let pair := fun ω => (Y ω,X ω)
  have hm : Measurable pair := hy.prodMk hx
  letI : IsProbabilityMeasure (P.map Y) := ⟨by
    rw [Measure.map_apply hy MeasurableSet.univ,preimage_univ,measure_univ]⟩
  change P.map (translate ∘ pair) = _
  have e : P.map pair = _ := pair_map hy hx h hi
  rw [← Measure.map_map translate_meas hm,e,density_product,← e]
  ext A ha
  rw [withDensity_apply _ ha,Measure.map_apply hm ha,withDensity_apply _ (hm ha),
    ← lintegral_indicator ha,← lintegral_indicator (hm ha),
    lintegral_map ((show Measurable (fun z : Ξ × ℝ => ratio z.2) from ratio_meas.comp measurable_snd).indicator ha) hm]
  apply lintegral_congr
  intro ω
  change A.indicator (fun z : Ξ × ℝ => ratio z.2) (pair ω) =
    (pair ⁻¹' A).indicator (fun x => ratio (X x)) ω
  by_cases hw : pair ω ∈ A
  · rw [indicator_of_mem hw,indicator_of_mem (show ω ∈ pair ⁻¹' A from hw)]
  · rw [indicator_of_notMem hw,indicator_of_notMem (show ω ∉ pair ⁻¹' A from hw)]

theorem rank_density (hy : Measurable Y) (hx : Measurable X)
    (h : HasLaw X standard P) (hi : IndepFun Y X P)
    {R : Ξ × ℝ → Ω} (mr : Measurable R) {T : Ω → Ω}
    (orig : ∀ᵐ ω ∂P, R (Y ω,X ω) = ω)
    (shift : ∀ᵐ ω ∂P, R (Y ω,X ω + 1) = T ω) :
    densityLaw P X T := by
  unfold densityLaw
  have e : P.map (R ∘ (fun ω => (Y ω,X ω+1))) = P.map T := Measure.map_congr shift
  rw [← e,← Measure.map_map mr (show Measurable (fun ω => (Y ω,X ω+1)) from hy.prodMk (hx.add measurable_const)),
    tilted_pair hy hx h hi,Measure.map_map mr (hy.prodMk hx)]
  have ae : R ∘ (fun ω => (Y ω,X ω)) =ᵐ[P.withDensity (fun ω => ratio (X ω))] id :=
    (withDensity_absolutelyContinuous _ _).ae_eq orig
  rw [Measure.map_congr ae,Measure.map_id]
  rfl

theorem rank_shift {F : Filtration ℝ≥0 m} (hy : Measurable Y) (hx : Measurable X)
    (h : HasLaw X standard P) (hi : IndepFun Y X P)
    (past : F 0 ≤ aug P (MeasurableSpace.comap Y d))
    {R : Ξ × ℝ → Ω} (mr : Measurable R) {T : Ω → Ω} (mt : Measurable T)
    (orig : ∀ᵐ ω ∂P, R (Y ω,X ω) = ω)
    (shift : ∀ᵐ ω ∂P, R (Y ω,X ω + 1) = T ω)
    (fixed : ∀ᵐ ω ∂P, Y (T ω) = Y ω) :
    Shift P (F 0) X T := by
  have law := rank_density hy hx h hi mr orig shift
  have ac : QuasiMeasurePreserving T P P := by
    refine ⟨mt.aemeasurable,?_⟩
    unfold densityLaw at law
    rw [law]
    exact withDensity_absolutelyContinuous _ _
  refine ⟨hx,h,indep_of_indep_of_le (aug_indep hi.symm) (le_aug _ _) past,mt,?_,law⟩
  intro A ha
  obtain ⟨_,⟨B,_,rfl⟩,he⟩ := past _ ha
  have eq : T ⁻¹' (Y ⁻¹' B) =ᵐ[P] Y ⁻¹' B := by
    filter_upwards [fixed] with ω hw
    exact Iff.of_eq (congrArg (· ∈ B) hw)
  exact (ac.preimage_ae_eq he).trans (eq.trans he.symm)

#print axioms rank_shift
#print axioms shifted_standard
#print axioms product_shift
#print axioms rank_density
end DS5.Gauss
