import CMGaussianUniform

/-! Joint Cameron-Martin formula with arbitrary information available
at the restart. Conditioning is with respect to the full filtration,
including additional randomness. -/
noncomputable section
set_option maxHeartbeats 450000
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)
    {A : Type*} [MeasurableSpace A] {g : Ω → A}

def rawPair (g : Ω → A) (ω : Ω) := (g ω,totalWhite W ω)

def pushRecord (B : NoiseSet) := Prod.map (id : A → A) (translate (unitCell B))

theorem start_shift (B : NoiseSet) (hB : 0 < volume.real B.carrier)
    (hg : Measurable[F 0] g) :
    (P.map (rawPair W g)).map (pushRecord B) =
    (P.map (rawPair W g)).withDensity (fun z => tilt (unitCoord B z.2)) := by
  have mg := hg.mono (F.le 0) le_rfl
  have he : P.map (rawPair W g) = (P.map g).prod (P.map (totalWhite W)) :=
    (indepFun_iff_map_prod_eq_prod_map_map mg.aemeasurable
      (total_meas W).aemeasurable).mp (initial_indep W hg).symm
  rw [he,pushRecord,← Measure.map_prod_map _ _ measurable_id (measurable_translate _),
    Measure.map_id,record_image W B hB,prod_withDensity_right (tilt_meas.comp (unit_meas B))]
  rfl

theorem input_formula (B : NoiseSet) (hB : 0 < volume.real B.carrier)
    (hg : Measurable[F 0] g) {f : A × NoiseRecord → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ ω, f (g ω,translate (unitCell B) (totalWhite W ω)) ∂P) =
      ∫⁻ ω, tilt (unitCoord B (totalWhite W ω)) * f (g ω,totalWhite W ω) ∂P := by
  have mp : Measurable (rawPair W g) := (hg.mono (F.le 0) le_rfl).prodMk (total_meas W)
  have mt : Measurable (pushRecord (A:=A) B) := measurable_id.prodMap (measurable_translate _)
  have md : Measurable (fun z : A × NoiseRecord => tilt (unitCoord B z.2)) :=
    (tilt_meas.comp (unit_meas B)).comp measurable_snd
  let d := fun z : A × NoiseRecord => tilt (unitCoord B z.2)
  let T := pushRecord (A:=A) B
  have md' : Measurable d := md
  calc
    _ = ∫⁻ z, (f ∘ T) z ∂P.map (rawPair W g) := (lintegral_map (mf.comp mt) mp).symm
    _ = ∫⁻ z, f z ∂(P.map (rawPair W g)).map T := (lintegral_map mf mt).symm
    _ = ∫⁻ z, f z ∂(P.map (rawPair W g)).withDensity d := by unfold T; rw [start_shift W B hB hg]
    _ = ∫⁻ z, (d*f) z ∂P.map (rawPair W g) :=
      lintegral_withDensity_eq_lintegral_mul _ md' mf
    _ = _ := lintegral_map (md'.mul mf) mp

theorem set_formula (B : NoiseSet) (hB : 0 < volume.real B.carrier)
    (hg : Measurable[F 0] g) {f : A × NoiseRecord → ℝ≥0∞} (mf : Measurable f)
    {E : Set Ω} (he : MeasurableSet[F 0] E) :
    (∫⁻ ω in E, f (g ω,translate (unitCell B) (totalWhite W ω)) ∂P) =
      ∫⁻ ω in E, tilt (unitCoord B (totalWhite W ω)) * f (g ω,totalWhite W ω) ∂P := by
  let g' := fun ω => (g ω,E.indicator (fun _ => (1:ℝ≥0∞)) ω)
  have mg : Measurable[F 0] g' := hg.prodMk (measurable_const.indicator he)
  let f' := fun z : (A × ℝ≥0∞) × NoiseRecord => z.1.2 * f (z.1.1,z.2)
  have mf' : Measurable f' := measurable_fst.snd.mul (mf.comp
    (measurable_fst.fst.prodMk measurable_snd))
  rw [← lintegral_indicator (F.le 0 _ he),← lintegral_indicator (F.le 0 _ he)]
  refine Eq.trans ?_ ((input_formula W B hB mg mf').trans ?_)
  · apply lintegral_congr; intro ω
    by_cases h : ω ∈ E <;> simp [f',g',h]
  · apply lintegral_congr; intro ω
    by_cases h : ω ∈ E <;> simp [f',g',h]

end DotCM.Mix
#check @DotCM.Mix.start_shift
#print axioms DotCM.Mix.start_shift
#check @DotCM.Mix.input_formula
#print axioms DotCM.Mix.input_formula
#check @DotCM.Mix.set_formula
#print axioms DotCM.Mix.set_formula
