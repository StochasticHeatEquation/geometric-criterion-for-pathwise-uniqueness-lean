import CMBandLaw
import Unified.Local17.JumpDriver

/-! Physical units. Time starts at an arbitrary cut s, the mark unit
is h^(3/(2α)). The exchange acts on the normalized mark while leaving
both the physical time and location pointwise fixed. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable (a : Index) {c u v z : ℝ}

open Unified.Local17.Zoom.Jump (markUnit mark_unit_pos mark_map)
variable {s h : ℝ≥0} {x d : ℝ}

def actualMark (d c z : ℝ) := d * exchange a c (z/d)

def interval (d c : ℝ) := (fun z => z/d) ⁻¹' Icc 1 c

theorem mark_restrict (hd : 0 < d) (c : ℝ) :
    ((marks a).restrict (interval d c)).map (fun z => z/d) =
      ENNReal.ofReal (d ^ (-a.val)) • ((marks a).restrict (Icc 1 c)) := by
  rw [interval,← Measure.restrict_map (by fun_prop) measurableSet_Icc,
    mark_map a hd,Measure.restrict_smul]

theorem actualMark_law (hd : 0 < d) (hc : 1 < c) :
    MeasurePreserving (actualMark a d c) ((marks a).restrict (interval d c))
      ((marks a).restrict (interval d c)) := by
  let f := fun z => z/d
  let g := fun z => d*z
  have mf : Measurable f := by unfold f; fun_prop
  have mg : Measurable g := by unfold g; fun_prop
  have e : g ∘ f = id := funext fun z => mul_div_cancel₀ z hd.ne'
  have hl := exchange_law a hc
  refine ⟨mg.comp (hl.measurable.comp mf),?_⟩
  suffices ha : (((marks a).restrict (interval d c)).map f).map (exchange a c) =
       ((marks a).restrict (interval d c)).map f by
    change Measure.map (g ∘ exchange a c ∘ f) _ = _
    rw [← Measure.map_map mg (hl.measurable.comp mf),← Measure.map_map hl.measurable mf,ha,
      Measure.map_map mg mf,e,Measure.map_id]
  unfold f
  rw [mark_restrict a hd c,Measure.map_smul _ hl.measurable.aemeasurable,hl.map_eq]

theorem actualMark_twice (hd : 0 < d) (hc : 1 < c) (hz : z ∈ interval d c) :
    actualMark a d c (actualMark a d c z) = z := by
  rw [actualMark,actualMark,mul_div_cancel_left₀ _ hd.ne',exchange_twice a hc hz,
    mul_div_cancel₀ _ hd.ne']

theorem actualMark_in (hd : 0 < d) (hc : 1 < c) (hz : z ∈ interval d c) :
    actualMark a d c z ∈ interval d c := by
  change actualMark a d c z / d ∈ Icc 1 c
  rw [actualMark,mul_div_cancel_left₀ _ hd.ne']
  exact exchange_in a hc hz

def calendar (s h : ℝ≥0) := Icc (s+h/4) (s+h/2)

def location (h : ℝ≥0) (x : ℝ) := Icc (x-Real.sqrt h/4) (x+Real.sqrt h/4)

theorem calendar_finite (s h : ℝ≥0) :
    ((volume : Measure ℝ).comap NNReal.toReal) (calendar s h) ≠ ∞ := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hs : NNReal.toReal '' calendar s h ⊆ Icc (0:ℝ) ((s+h/2:ℝ≥0):ℝ) := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨t.val_nonneg,ht.2⟩
  rw [he.comap_apply]
  exact ne_top_of_le_ne_top (by rw [Real.volume_Icc];finiteness) (measure_mono hs)

theorem interval_finite (hd : 0 < d) (hc : 1 < c) :
    marks a (interval d c) ≠ ∞ := by
  have e := congrArg (fun μ : Measure ℝ => μ univ) (mark_restrict a hd c)
  change Measure.map _ _ univ = _ at e
  simp only [Measure.map_apply (by fun_prop : Measurable (fun z : ℝ => z/d)) MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,smul_apply,smul_eq_mul] at e
  rw [e,band_mass a hc.le]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

def actualBand (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) : Window a where
  carrier := calendar s h ×ˢ location h x ×ˢ interval (markUnit a h) c
  measurable := measurableSet_Icc.prod (measurableSet_Icc.prod
    ((measurable_id.div_const _ ) measurableSet_Icc))
  finite := by
    rw [intensity_rectangle,location,Real.volume_Icc]
    exact ENNReal.mul_ne_top (calendar_finite s h) (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (interval_finite a (mark_unit_pos a hh) hc))

def swapAt (h : ℝ≥0) (c : ℝ) (p : Point) : Point :=
  (p.1,p.2.1,actualMark a (markUnit a h) c p.2.2)

theorem swapAt_preserves (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) :
    preserves (actualBand a s hh x hc) (swapAt a h c) :=
  fun _ hp => ⟨⟨hp.1,hp.2.1,actualMark_in a (mark_unit_pos a hh) hc hp.2.2⟩,rfl⟩

theorem swapAt_law (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) :
    let B := actualBand a s hh x hc
    MeasurePreserving (swapAt a h c) ((intensity a).restrict B.carrier)
      ((intensity a).restrict B.carrier) := by
  let t := (volume : Measure ℝ).comap NNReal.toReal
  have : SigmaFinite t := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  let v := (volume : Measure ℝ)
  have l := (MeasurePreserving.id (t.restrict (calendar s h))).prod
    ((MeasurePreserving.id (v.restrict (location h x))).prod
      (actualMark_law a (mark_unit_pos a hh) hc))
  rw [Measure.prod_restrict,Measure.prod_restrict] at l
  exact l

end DotCM.Gate
#check @DotCM.Gate.mark_restrict
#print axioms DotCM.Gate.mark_restrict
#check @DotCM.Gate.actualMark_law
#print axioms DotCM.Gate.actualMark_law
#check @DotCM.Gate.actualMark_twice
#print axioms DotCM.Gate.actualMark_twice
#check @DotCM.Gate.actualMark_in
#print axioms DotCM.Gate.actualMark_in
#check @DotCM.Gate.calendar_finite
#print axioms DotCM.Gate.calendar_finite
#check @DotCM.Gate.interval_finite
#print axioms DotCM.Gate.interval_finite
#check @DotCM.Gate.swapAt_preserves
#print axioms DotCM.Gate.swapAt_preserves
#check @DotCM.Gate.swapAt_law
#print axioms DotCM.Gate.swapAt_law
