import CMMeckeEdit
import CMMarkTurn

/-! The closed normalized edit box in the actual marked space.
Only a single leading mark can change. The involution preserves the
distribution of the entire Poisson record on its counting sigma-field. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable (a : Index) {c u v z : ℝ}

def ticks := Icc ((1:ℝ≥0)/4) (1/2)
def sites := Icc (-(1:ℝ)/4) (1/4)

theorem clock_fin : ((volume : Measure ℝ).comap NNReal.toReal) ticks ≠ ∞ := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hs : NNReal.toReal '' ticks ⊆ Icc (0:ℝ) 1 := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨t.val_nonneg,by exact_mod_cast (ht.2.trans (by norm_num : (1:ℝ≥0)/2 ≤ 1))⟩
  rw [he.comap_apply]
  exact ne_top_of_le_ne_top (by rw [Real.volume_Icc];finiteness) (measure_mono hs)

def band (c : ℝ) (hc : 1 < c) : Window a where
  carrier := ticks ×ˢ sites ×ˢ Icc 1 c
  measurable := measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  finite := by
    rw [intensity_rectangle,sites,Real.volume_Icc,band_mass a hc.le]
    exact ENNReal.mul_ne_top clock_fin (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)

def switch (c : ℝ) (p : Point) : Point := (p.1,p.2.1,exchange a c p.2.2)

theorem band_preserves (hc : 1 < c) : preserves (band a c hc) (switch a c) :=
  fun _ hp => ⟨⟨hp.1,hp.2.1,exchange_in a hc hp.2.2⟩,rfl⟩

theorem band_intensity (hc : 1 < c) :
    MeasurePreserving (switch a c) ((intensity a).restrict (band a c hc).carrier)
      ((intensity a).restrict (band a c hc).carrier) := by
  let t := (volume : Measure ℝ).comap NNReal.toReal
  have : SigmaFinite t := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  let v := (volume : Measure ℝ)
  have l := (MeasurePreserving.id (t.restrict ticks)).prod
    ((MeasurePreserving.id (v.restrict sites)).prod (exchange_law a hc))
  rw [Measure.prod_restrict,Measure.prod_restrict] at l
  exact l

def edit (c : ℝ) (hc : 1 < c) := act (band a c hc) (switch a c)

theorem edit_inverse (hc : 1 < c) : Function.Involutive (edit a c hc) := by
  have hf := (band_intensity a hc).measurable
  apply act_inverse _ hf hf (band_preserves a hc)
  intro p hp
  simp only [switch,exchange_twice a hc hp.2.2]

theorem edit_meas (hc : 1 < c) : Measurable (edit a c hc) :=
  act_meas _ (band_intensity a hc).measurable

theorem edit_low (hc : 1 < c) {ν : Measure Point} {p : Point}
    (hp : first (band a c hc) p ν) (hl : rank a c p.2.2 < 1/2) :
    let z := unrank a c (rank a c p.2.2 + 1/2)
    p.2.2 < z ∧ z ∈ Icc 1 c ∧
      ν = rest (band a c hc) ν + Measure.dirac p ∧
      edit a c hc ν = rest (band a c hc) ν + Measure.dirac (p.1,p.2.1,z) := by
  have hz := hp.2.1.2.2
  obtain ⟨hlt,e⟩ := exchange_up a hc hz hl
  dsimp only
  rw [← e]
  refine ⟨hlt,exchange_in a hc hz,?_,act_one _ hp (band_intensity a hc).measurable⟩
  rw [← chosen_single _ hp,split]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)

theorem edit_law (hc : 1 < c) :
    MeasurePreserving (edit a c hc) (P.map D.N) (P.map D.N) := by
  have mn : Measurable D.N := Measure.measurable_of_measurable_coe _ D.eval
  refine ⟨edit_meas a hc,?_⟩
  rw [Measure.map_map (edit_meas a hc) mn]
  ext S hs
  have e := integral_edit (band a c hc) D (band_preserves a hc) (band_intensity a hc)
    ((measurable_const (a:=(1:ℝ≥0∞))).indicator hs)
  rw [Measure.map_apply ((edit_meas a hc).comp mn) hs,Measure.map_apply mn hs]
  change (∫⁻ ω, S.indicator (fun _ => (1:ℝ≥0∞)) ((edit a c hc ∘ D.N) ω) ∂P) =
    (∫⁻ ω, S.indicator (fun _ => (1:ℝ≥0∞)) (D.N ω) ∂P) at e
  simp only [← indicator_comp_right,
    lintegral_indicator (mn hs),lintegral_indicator (mn ((edit_meas a hc) hs)),Function.comp_apply,lintegral_const,one_mul,Measure.restrict_apply_univ] at e
  exact e

end DotCM.Gate
#check @DotCM.Gate.clock_fin
#print axioms DotCM.Gate.clock_fin
#check @DotCM.Gate.band_preserves
#print axioms DotCM.Gate.band_preserves
#check @DotCM.Gate.band_intensity
#print axioms DotCM.Gate.band_intensity
#check @DotCM.Gate.edit_inverse
#print axioms DotCM.Gate.edit_inverse
#check @DotCM.Gate.edit_meas
#print axioms DotCM.Gate.edit_meas
#check @DotCM.Gate.edit_low
#print axioms DotCM.Gate.edit_low
#check @DotCM.Gate.edit_law
#print axioms DotCM.Gate.edit_law
