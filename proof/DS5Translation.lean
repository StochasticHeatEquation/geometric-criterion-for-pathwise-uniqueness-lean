import DS5White

/-! Translate the full observed white array, jointly with an arbitrary
    starting variable. Covers every positive-time rational rectangle.
    The original outcome does not require a pointwise translation operator. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real SheTheorem
open scoped NNReal ENNReal
namespace DS5.Gauss
set_option maxHeartbeats 2200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {Ξ : Type*} [d : MeasurableSpace Ξ] {Δ : Type*}
  [MeasurableSpace Δ] {Z : Ω → Ξ} {Y : Ω → Δ} {X : Ω → ℝ}

theorem pair_independent (hz : Measurable Z) (hy : Measurable Y) (hx : Measurable X)
    (hi : IndepFun Z (fun ω => (Y ω,X ω)) P) (hj : IndepFun Y X P) :
    IndepFun (fun ω => (Z ω,Y ω)) X P := by
  have h : IndepFun Z Y P := hi.comp measurable_id measurable_fst
  rw [indepFun_iff_map_prod_eq_prod_map_map (hz.prodMk hy).aemeasurable hx.aemeasurable,
    h.map_prod_eq_prod_map_map hz.aemeasurable hy.aemeasurable]
  letI : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply hx MeasurableSet.univ,preimage_univ,measure_univ]⟩
  letI : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply hy MeasurableSet.univ,preimage_univ,measure_univ]⟩
  rw [← MeasurableEquiv.prodAssoc.map_measurableEquiv_injective.eq_iff,
    Measure.prodAssoc_prod,Measure.map_map MeasurableEquiv.prodAssoc.measurable
      ((hz.prodMk hy).prodMk hx)]
  change P.map (fun ω => (Z ω,Y ω,X ω)) = _
  rw [hi.map_prod_eq_prod_map_map hz.aemeasurable (hy.prodMk hx).aemeasurable,
    hj.map_prod_eq_prod_map_map hy.aemeasurable hx.aemeasurable]

abbrev PositiveSet := {A : NoiseSet // ∀ p ∈ A.carrier, ((0:ℝ≥0):ℝ) < p.1}
abbrev ArrayW := PositiveSet → ℝ

variable (W : WhiteNoise P F)
def values (ω : Ω) (A : PositiveSet) := W.value A.val ω
def orthogonal (ω : Ω) (A : PositiveSet) := residual W A.val ω
def plus (ω : Ω) (A : PositiveSet) := W.value A.val ω + overlap A.val

theorem val_meas : Measurable (values W) :=
  measurable_pi_iff.mpr fun _ => W.measurable _
theorem ortho_meas : Measurable (orthogonal W) :=
  measurable_pi_iff.mpr fun _ => residual_meas W _
theorem plus_meas : Measurable (plus W) :=
  measurable_pi_iff.mpr fun _ => (W.measurable _).add measurable_const

theorem future_pair :
    Measurable[futureNoise W.value 0] (fun ω => (orthogonal W ω,coordinate W ω)) := by
  have h (A : PositiveSet) : Measurable[futureNoise W.value 0] (W.value A.val) :=
    Measurable.of_comap_le (le_iSup (fun B : PositiveSet =>
      MeasurableSpace.comap (W.value B.val) inferInstance) A)
  have hx : Measurable[futureNoise W.value 0] (coordinate W) :=
    measurable_const.mul (h ⟨rect,fun p hp =>
      lt_of_lt_of_le (by norm_num : ((0:ℝ≥0):ℝ) < 1/4) hp.1.1⟩)
  have hy : Measurable[futureNoise W.value 0] (orthogonal W) := by
    letI : MeasurableSpace Ω := futureNoise W.value 0
    exact measurable_pi_iff.mpr fun A => (h A).sub (measurable_const.mul hx)
  exact hy.prodMk hx

theorem indep_start (hz : Measurable[F 0] Z) :
    IndepFun (fun ω => (Z ω,orthogonal W ω)) (coordinate W) P := by
  have h : IndepFun Z (fun ω => (orthogonal W ω,coordinate W ω)) P :=
    indep_of_indep_of_le (W.future 0) hz.comap_le (future_pair W).comap_le
  have proj : Measurable (fun (x : NoiseSet → ℝ) (A : PositiveSet) => x A.val) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  exact pair_independent (hz.mono (F.le 0) le_rfl) (ortho_meas W) (coordinate_meas W) h
    ((residual_indep W).comp proj measurable_id)

def rebuild (z : (Ξ × ArrayW) × ℝ) : Ξ × ArrayW :=
  (z.1.1,fun A => z.1.2 A + overlap A.val * z.2)
theorem rebuild_meas : Measurable (rebuild (Ξ:=Ξ)) :=
  measurable_fst.fst.prodMk (measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp measurable_fst.snd).add (measurable_const.mul measurable_snd))

theorem translated_law (hz : Measurable[F 0] Z) :
    P.map (fun ω => (Z ω,plus W ω)) =
      (P.withDensity (fun ω => ratio (coordinate W ω))).map (fun ω => (Z ω,values W ω)) := by
  let Y := fun ω => (Z ω,orthogonal W ω)
  have my : Measurable Y := (hz.mono (F.le 0) le_rfl).prodMk (ortho_meas W)
  have left : rebuild ∘ (fun ω => (Y ω,coordinate W ω + 1)) =
      (fun ω => (Z ω,plus W ω)) := by
    funext ω
    refine Prod.ext rfl ?_
    funext A
    simp only [Function.comp_apply,rebuild,Y,plus,orthogonal,residual]
    ring
  have right : rebuild ∘ (fun ω => (Y ω,coordinate W ω)) =
      (fun ω => (Z ω,values W ω)) := by
    funext ω
    refine Prod.ext rfl ?_
    funext A
    simp [rebuild,Y,values,orthogonal,residual]
  rw [← left,← right,← Measure.map_map rebuild_meas
    (show Measurable (fun ω => (Y ω,coordinate W ω + 1)) from
      my.prodMk ((coordinate_meas W).add measurable_const)),
    tilted_pair my (coordinate_meas W) (coordinate_law W) (indep_start W hz),
    Measure.map_map rebuild_meas (my.prodMk (coordinate_meas W))]

#print axioms pair_independent
#print axioms indep_start
#print axioms translated_law
end DS5.Gauss
