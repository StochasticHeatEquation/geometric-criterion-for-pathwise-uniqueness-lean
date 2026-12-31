import DS5R16Push
import DS5ShiftLaw
import Unified.Local17.JumpDriver

/-! The physical mark is divided by d, shifted by half a unit in its
    conditional cumulative distribution, and multiplied back by d. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified Unified.Stable
open DS5.Config DS5.First Unified.Theory11.Insertion
open scoped NNReal ENNReal Classical
namespace DS5.Push
set_option maxHeartbeats 2300000
variable {a : Index} {W : Window a} {ν : Input} {p : Point}


open DS5.Marks
variable {ε d : ℝ}

def bandAt (ε d : ℝ) : Set ℝ := (fun y => y/d) ⁻¹' DS5.Marks.band ε
def lowerAt (a : Index) (ε d : ℝ) : Set ℝ := {y | cdf a ε (y/d) < 1/2}
def bump (a : Index) (ε d : ℝ) (y : ℝ) := raiseMark a ε (y/d) * d
def shift (a : Index) (ε d : ℝ) (p : Point) := (p.1,p.2.1,bump a ε d p.2.2)
def low (a : Index) (ε d : ℝ) : Set Point :=
  (fun p : Point => p.2.2) ⁻¹' lowerAt a ε d

theorem lower_meas (a : Index) (ε d : ℝ) : MeasurableSet (lowerAt a ε d) :=
  ((cdf_meas a ε).comp (show Measurable (fun y : ℝ => y/d) by fun_prop)) measurableSet_Iio

theorem low_meas (a : Index) (ε d : ℝ) : MeasurableSet (low a ε d) :=
  (measurable_snd.comp measurable_snd) (lower_meas a ε d)

theorem bump_meas (a : Index) (ε d : ℝ) : Measurable (bump a ε d) := by
  have hm : Measurable (raiseMark a ε) :=
    (quantile_meas a ε).comp ((cdf_meas a ε).add_const (1/2:ℝ))
  exact (hm.comp (show Measurable (fun y : ℝ => y/d) by fun_prop)).mul_const d

theorem shift_meas (a : Index) (ε d : ℝ) : Measurable (shift a ε d) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((bump_meas a ε d).comp (measurable_snd.comp measurable_snd)))

theorem bump_inside (he : 0 < ε) (hd : 0 < d) {y : ℝ}
    (hy : y ∈ bandAt ε d) (lo : y ∈ lowerAt a ε d) :
    bump a ε d y ∈ bandAt ε d ∧ y < bump a ε d y := by
  obtain ⟨inside,_,gap',_⟩ := raised_bounds a he (z:=y/d) hy lo
  constructor
  · change raiseMark a ε (y/d) * d / d ∈ DS5.Marks.band ε
    rw [mul_div_cancel_right₀ _ hd.ne']
    exact inside
  exact (div_lt_iff₀ hd).mp (sub_pos.mp ((gap_pos a he).trans_le gap'))

theorem band_price (a : Index) (he : 0 < ε) (hd : 0 < d) :
    (((marks a).restrict (bandAt ε d)).restrict (lowerAt a ε d)).map (bump a ε d) ≤
      (marks a).restrict (bandAt ε d) := by
  let f := fun z : ℝ => z/d
  let g := fun z : ℝ => z*d
  let H := {z | z ∈ DS5.Marks.band ε ∧ cdf a ε z < 1/2}
  have mf : Measurable f := by unfold f; fun_prop
  have mg : Measurable g := by unfold g; fun_prop
  have mh : MeasurableSet H := measurableSet_Icc.inter ((cdf_meas a ε) measurableSet_Iio)
  have mr : Measurable (raiseMark a ε) :=
    (quantile_meas a ε).comp ((cdf_meas a ε).add_const (1/2:ℝ))
  have eq (S : Set ℝ) (ms : MeasurableSet S) :
      ((marks a).restrict (f ⁻¹' S)).map f =
        ENNReal.ofReal (d ^ (-a.val)) • (marks a).restrict S := by
    rw [← Measure.restrict_map mf ms,show (marks a).map f = _ from
      Unified.Local17.Zoom.Jump.mark_map a hd,Measure.restrict_smul]
  have price : ((((marks a).restrict (f ⁻¹' H)).map f).map (raiseMark a ε)) ≤
      ((marks a).restrict (f ⁻¹' DS5.Marks.band ε)).map f := by
    rw [eq H mh,eq (DS5.Marks.band ε) measurableSet_Icc,Measure.map_smul] <;> try exact mr.aemeasurable
    exact Measure.le_iff.mpr fun S ms => by
      simp only [Measure.smul_apply,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (raised_dominated a he S) (by positivity)
  have comp := Measure.map_mono price mg
  rw [Measure.map_map mg mr,Measure.map_map (mg.comp mr) mf,Measure.map_map mg mf,
    show g ∘ f = id from funext (fun z => div_mul_cancel₀ z hd.ne'),Measure.map_id] at comp
  rw [Measure.restrict_restrict (lower_meas a ε d),inter_comm]
  exact comp

variable {T : Set ℝ≥0} {X : Set ℝ}

theorem stream_price (W : Window a)
    (box : W.carrier = T ×ˢ (X ×ˢ bandAt ε d)) (he : 0 < ε) (hd : 0 < d) :
    ((stream W).restrict (low a ε d)).map (shift a ε d) ≤ stream W := by
  let U := ((volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ)).restrict T
  let V := (volume : Measure ℝ).restrict X
  let M := (marks a).restrict (bandAt ε d)
  have src : stream W = U.prod (V.prod M) := by
    unfold stream intensity U V M
    rw [box,Measure.prod_restrict,Measure.prod_restrict]
  have restrict : U.prod (V.prod (M.restrict (lowerAt a ε d))) =
      (stream W).restrict (low a ε d) := by
    rw [src,show low a ε d = univ ×ˢ (univ ×ˢ lowerAt a ε d) by ext z; simp [low],
      ← Measure.prod_restrict,← Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_univ]
  rw [← restrict,src]
  change (U.prod (V.prod (M.restrict (lowerAt a ε d)))).map
    (Prod.map id (Prod.map id (bump a ε d))) ≤ _
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap (bump_meas a ε d)),
    ← Measure.map_prod_map _ _ measurable_id (bump_meas a ε d),Measure.map_id,Measure.map_id]
  exact Measure.prod_mono le_rfl (Measure.prod_mono le_rfl (band_price a he hd))

#print axioms bump_inside
#print axioms band_price
#print axioms stream_price
end DS5.Push
