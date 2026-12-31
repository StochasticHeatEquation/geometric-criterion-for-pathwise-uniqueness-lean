import CommonCost

/- On the extension P ⊗ (law(A|L) × law(A|R)), the two samples are
independent if the conditioning variables L,R are independent. Each
sample keeps its entire joint law with its own retained variable.
No strong representation of a solution by noise is used. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

variable {S I Y Z : Type*} [MeasurableSpace S] [MeasurableSpace I] [MeasurableSpace Y]
  [MeasurableSpace Z] {P : Measure S} [IsProbabilityMeasure P]
  {L R : S → I} {K H : Kernel I Y}

theorem partialResample (mL : Measurable L) (mG : Measurable (G : Z → Y))
    (B : Kernel S Z) [IsMarkovKernel B] [IsMarkovKernel K]
    (law : ∀ w, (B w).map G = K (L w)) :
    (P ⊗ₘ B).map (fun z => (L z.1,G z.2)) = P.map L ⊗ₘ K := by
  apply Measure.ext_prod
  intro U V mU mV
  erw [Measure.map_apply ((mL.comp measurable_fst).prodMk (mG.comp measurable_snd)) (mU.prod mV),
    Measure.compProd_apply_prod mU mV, setLIntegral_map mU (K.measurable_coe mV) mL]
  change (P ⊗ₘ B) ((L ⁻¹' U) ×ˢ (G ⁻¹' V)) = _
  rw [Measure.compProd_apply_prod (mL mU) (mG mV)]
  exact lintegral_congr fun w => by rw [← Measure.map_apply mG mV,law]

theorem independentResample (mL : Measurable L) (mR : Measurable R)
    (ind : P.map (fun w => (L w,R w)) = (P.map L).prod (P.map R))
    (K H : Kernel I Y) [IsMarkovKernel K] [IsMarkovKernel H] :
    (P ⊗ₘ (K.comap L mL ×ₖ H.comap R mR)).snd =
      ((P.map L).bind K).prod ((P.map R).bind H) := by
  rw [Measure.snd_compProd]
  apply Measure.ext_prod
  intro U V mU mV
  have mu := K.measurable_coe mU
  have mv := H.measurable_coe mV
  erw [Measure.bind_apply (mU.prod mV) (Kernel.aemeasurable _),Measure.prod_prod,
    Measure.bind_apply mU (Kernel.aemeasurable _),Measure.bind_apply mV (Kernel.aemeasurable _),
    ← lintegral_prod_mul mu.aemeasurable mv.aemeasurable,← ind,
    lintegral_map ((mu.comp measurable_fst).mul (mv.comp measurable_snd)) (mL.prodMk mR)]
  exact lintegral_congr fun w => by
    rw [Kernel.prod_apply,Measure.prod_prod,Kernel.comap_apply,Kernel.comap_apply]
    rfl

variable [StandardBorelSpace Y] [Nonempty Y] {A : S → Y}

noncomputable def resample (P : Measure S) [IsProbabilityMeasure P] (A : S → Y)
    (mL : Measurable L) (mR : Measurable R) :=
  P ⊗ₘ ((condDistrib A L P).comap L mL ×ₖ (condDistrib A R P).comap R mR)

theorem resampleLaw (mA : Measurable A) (mL : Measurable L) (mR : Measurable R)
    (ind : P.map (fun w => (L w,R w)) = (P.map L).prod (P.map R)) :
    let Q := resample P A mL mR
    IsProbabilityMeasure Q ∧ Q.fst = P ∧ Q.snd = (P.map A).prod (P.map A) ∧
      Q.map (fun z => (L z.1,z.2.1)) = P.map (fun w => (L w,A w)) ∧
      Q.map (fun z => (R z.1,z.2.2)) = P.map (fun w => (R w,A w)) := by
  let K := condDistrib A L P
  let H := condDistrib A R P
  have l : P.map L ⊗ₘ K = P.map (fun w => (L w,A w)) :=
    compProd_map_condDistrib mL.aemeasurable mA.aemeasurable
  have r : P.map R ⊗ₘ H = P.map (fun w => (R w,A w)) :=
    compProd_map_condDistrib mR.aemeasurable mA.aemeasurable
  refine ⟨by unfold resample; infer_instance,Measure.fst_compProd _ _,?_,?_,?_⟩
  · rw [resample,independentResample mL mR ind]
    rw [← Measure.snd_compProd,← Measure.snd_compProd,l,r,
      Measure.snd_map_prodMk mL mA,Measure.snd_map_prodMk mR mA]
  · refine (partialResample mL measurable_fst _ (K:=K) ?_).trans l
    intro w
    rw [Kernel.prod_apply,Measure.map_fst_prod,measure_univ,one_smul]
    rfl
  · refine (partialResample mR measurable_snd _ (K:=H) ?_).trans r
    intro w
    rw [Kernel.prod_apply,Measure.map_snd_prod,measure_univ,one_smul]
    rfl


theorem orderByMass (ν ξ : FiniteMeasure ℝ) :
    (ξ : Measure ℝ) ≤ ν ↔
    (variationState ν ξ : Measure ℝ).real univ + (ξ : Measure ℝ).real univ ≤
      (ν : Measure ℝ).real univ := by
  constructor
  · intro e
    have h : (variationState ν ξ : Measure ℝ) + (ξ : Measure ℝ) = ν := by
      change ((ν : Measure ℝ).toSignedMeasure - (ξ : Measure ℝ).toSignedMeasure).totalVariation +
          (ξ : Measure ℝ) = ν
      rw [SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub,
        Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
        Measure.jordanDecompositionOfToSignedMeasureSub_negPart,Measure.sub_eq_zero_of_le e,
        add_zero,Measure.sub_add_cancel_of_le e]
    exact (show (variationState ν ξ : Measure ℝ).real univ + (ξ : Measure ℝ).real univ =
      ((variationState ν ξ : Measure ℝ) + (ξ : Measure ℝ)).real univ by
        rw [Measure.real_def,Measure.real_def,Measure.real_def,add_apply,
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]).trans_le (by rw [h])
  · intro h
    rw [Measure.le_iff]
    intro U mu
    have b (E : Set ℝ) (me : MeasurableSet E) :
        |(ν : Measure ℝ).real E - (ξ : Measure ℝ).real E| ≤
          (variationState ν ξ : Measure ℝ).real E := by
      rw [← Measure.toSignedMeasure_sub_apply me,← Real.norm_eq_abs]
      exact SignedMeasure.norm_le_totalVariation _ _
    have g := (abs_le.mp (b U mu)).1
    have f := (abs_le.mp (b _ mu.compl)).2
    rw [measureReal_compl mu,measureReal_compl mu,measureReal_compl mu] at f
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (ξ : Measure ℝ).real U ≤ (ν : Measure ℝ).real U
    linarith

theorem orderMeas {A B : S → FiniteMeasure ℝ} (ma : Measurable A) (mb : Measurable B) :
    MeasurableSet {w | (A w : Measure ℝ) ≤ B w} := by
  have m (f : S → FiniteMeasure ℝ) (mf : Measurable f) :
      Measurable (fun w => (f w : Measure ℝ).real univ) :=
    ((Measure.measurable_coe MeasurableSet.univ).comp mf.subtypeVal).ennreal_toReal
  simp_rw [orderByMass]
  exact measurableSet_le ((m _ (variationMeas mb ma)).add (m _ ma)) (m _ mb)

omit [IsProbabilityMeasure P] [StandardBorelSpace Y] [Nonempty Y] in
theorem retainOrder {D : S → FiniteMeasure ℝ} (mA : Measurable A) (md : Measurable D)
    (out : Y → FiniteMeasure ℝ) (mo : Measurable out)
    (le : ∀ᵐ w ∂P, (D w : Measure ℝ) ≤ out (A w))
    {Q : Measure Z} {d : Z → FiniteMeasure ℝ} {y : Z → Y} (md' : Measurable d) (my : Measurable y)
    (eq : Q.map (fun z => (d z,y z)) = P.map (fun w => (D w,A w))) :
    ∀ᵐ z ∂Q, (d z : Measure ℝ) ≤ out (y z) := by
  have h : ∀ᵐ p ∂P.map (fun w => (D w,A w)), (p.1 : Measure ℝ) ≤ out p.2 :=
    (ae_map_iff (md.prodMk mA).aemeasurable (orderMeas measurable_fst (mo.comp measurable_snd))).mpr le
  rw [← eq] at h
  exact ae_of_ae_map (md'.prodMk my).aemeasurable h

end CriticalGeometry
