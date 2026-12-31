import DS5R16Splice

/-! Reverse the actual mark move on its image. The upper endpoint is
    excluded and the midpoint belongs to the inverse channel. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified Unified.Stable
open DS5.Config DS5.First Unified.Theory11.Insertion
open scoped NNReal ENNReal Classical
namespace DS5.Push
set_option maxHeartbeats 2300000
variable {a : Index} {W : Window a} {ν : Input} {p : Point}


open DS5.Marks
variable {ε d : ℝ} {T : Set ℝ≥0} {X : Set ℝ}

def reset (a : Index) (ε y : ℝ) := quantile a ε (cdf a ε y - 1/2)
def highAt (a : Index) (ε d : ℝ) : Set ℝ :=
  {y | cdf a ε (y/d) ∈ Ico (1/2) 1}
def high (a : Index) (ε d : ℝ) : Set Point :=
  (fun p : Point => p.2.2) ⁻¹' highAt a ε d
def back (a : Index) (ε d : ℝ) (p : Point) :=
  (p.1,p.2.1,reset a ε (p.2.2/d) * d)

theorem reset_meas (a : Index) (ε : ℝ) : Measurable (reset a ε) :=
  (quantile_meas a ε).comp ((cdf_meas a ε).sub_const (1/2 : ℝ))

theorem highAt_meas (a : Index) (ε d : ℝ) : MeasurableSet (highAt a ε d) :=
  ((cdf_meas a ε).comp (show Measurable (fun z : ℝ => z/d) by fun_prop)) measurableSet_Ico

theorem high_meas (a : Index) (ε d : ℝ) : MeasurableSet (high a ε d) :=
  (measurable_snd.comp measurable_snd) (highAt_meas a ε d)

theorem reset_raise (he : 0 < ε) {z : ℝ} (mem : z ∈ DS5.Marks.band ε)
    (lo : cdf a ε z < 1/2) : reset a ε (raiseMark a ε z) = z := by
  rw [reset,(raised_bounds a he mem lo).2.1,add_sub_cancel_right,quantile_cdf a he mem.1]

theorem reset_law (a : Index) (he : 0 < ε) :
    (slice a ε (Ico (1/2) 1)).map (reset a ε) ≤ (marks a).restrict (DS5.Marks.band ε) := by
  have mr : Measurable (raiseMark a ε) :=
    (quantile_meas a ε).comp ((cdf_meas a ε).add_const (1/2:ℝ))
  have hs : MeasurableSet {z | z ∈ DS5.Marks.band ε ∧ cdf a ε z < 1/2} :=
    measurableSet_Icc.inter ((cdf_meas a ε) measurableSet_Iio)
  rw [← raised_law a he,Measure.map_map (reset_meas a ε) mr,
    Measure.map_congr (show reset a ε ∘ raiseMark a ε =ᵐ[(marks a).restrict _] id from
      (ae_restrict_mem hs).mono fun _ h => reset_raise he h.1 h.2),Measure.map_id]
  exact Measure.restrict_mono (show {z | z ∈ DS5.Marks.band ε ∧ cdf a ε z < 1/2} ⊆
    DS5.Marks.band ε from fun z hz => hz.1) le_rfl

theorem back_band (a : Index) (he : 0 < ε) (hd : 0 < d) :
    (((marks a).restrict (bandAt ε d)).restrict (highAt a ε d)).map
      (fun z => reset a ε (z/d) * d) ≤ (marks a).restrict (bandAt ε d) := by
  let f := fun z : ℝ => z/d
  let g := fun z : ℝ => z*d
  let H := cdf a ε ⁻¹' Ico (1/2) 1 ∩ DS5.Marks.band ε
  have mf : Measurable f := by unfold f; fun_prop
  have mg : Measurable g := by unfold g; fun_prop
  have mh : MeasurableSet H := ((cdf_meas a ε) measurableSet_Ico).inter measurableSet_Icc
  have mr := reset_meas a ε
  have eq (S : Set ℝ) (ms : MeasurableSet S) :
      ((marks a).restrict (f ⁻¹' S)).map f =
        ENNReal.ofReal (d ^ (-a.val)) • (marks a).restrict S := by
    rw [← Measure.restrict_map mf ms,show (marks a).map f = _ from
      Unified.Local17.Zoom.Jump.mark_map a hd,Measure.restrict_smul]
  have price : ((((marks a).restrict (f ⁻¹' H)).map f).map (reset a ε)) ≤
      ((marks a).restrict (f ⁻¹' DS5.Marks.band ε)).map f := by
    rw [eq H mh,eq (DS5.Marks.band ε) measurableSet_Icc,Measure.map_smul] <;>
      try exact mr.aemeasurable
    exact Measure.le_iff.mpr fun S ms => by
      simp only [Measure.smul_apply,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (reset_law a he S) (by positivity)
  have comp := Measure.map_mono price mg
  rw [Measure.map_map mg mr,Measure.map_map (mg.comp mr) mf,Measure.map_map mg mf,
    show g ∘ f = id from funext (fun z => div_mul_cancel₀ z hd.ne'),Measure.map_id] at comp
  rw [Measure.restrict_restrict (highAt_meas a ε d)]
  exact comp

theorem back_price (W : Window a)
    (box : W.carrier = T ×ˢ (X ×ˢ bandAt ε d)) (he : 0 < ε) (hd : 0 < d) :
    ((stream W).restrict (high a ε d)).map (back a ε d) ≤ stream W := by
  let U := ((volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ)).restrict T
  let V := (volume : Measure ℝ).restrict X
  let M := (marks a).restrict (bandAt ε d)
  let f := fun z : ℝ => reset a ε (z/d) * d
  have mf : Measurable f :=
    ((reset_meas a ε).comp (show Measurable (fun z : ℝ => z/d) by fun_prop)).mul_const d
  have src : stream W = U.prod (V.prod M) := by
    unfold stream intensity U V M
    rw [box,Measure.prod_restrict,Measure.prod_restrict]
  have restrict : U.prod (V.prod (M.restrict (highAt a ε d))) =
      (stream W).restrict (high a ε d) := by
    rw [src,show high a ε d = univ ×ˢ (univ ×ˢ highAt a ε d) by ext z; simp [high],
      ← Measure.prod_restrict,← Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_univ]
  rw [← restrict,src]
  change (U.prod (V.prod (M.restrict (highAt a ε d)))).map
    (Prod.map id (Prod.map id f)) ≤ _
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap mf),
    ← Measure.map_prod_map _ _ measurable_id mf,Measure.map_id,Measure.map_id]
  exact Measure.prod_mono le_rfl (Measure.prod_mono le_rfl (back_band a he hd))

theorem return_point (he : 0 < ε) (hd : 0 < d) (hy : p.2.2 ∈ bandAt ε d)
    (lo : p ∈ low a ε d) : shift a ε d p ∈ high a ε d ∧ back a ε d (shift a ε d p) = p := by
  have mem : p.2.2/d ∈ DS5.Marks.band ε := hy
  have e : cdf a ε (p.2.2/d) < 1/2 := lo
  constructor
  · change cdf a ε (raiseMark a ε (p.2.2/d)*d/d) ∈ Ico (1/2) 1
    rw [mul_div_cancel_right₀ _ hd.ne',(raised_bounds a he mem e).2.1]
    exact ⟨by linarith [(cdf_bounds a he mem).1],by linarith⟩
  simp only [back,shift,bump,mul_div_cancel_right₀ _ hd.ne',reset_raise he mem e,
    div_mul_cancel₀ _ hd.ne']

theorem send_point (he : 0 < ε) (hd : 0 < d) (hy : p.2.2 ∈ bandAt ε d)
    (hi : p ∈ high a ε d) : (back a ε d p).2.2 ∈ bandAt ε d ∧ back a ε d p ∈ low a ε d ∧
      shift a ε d (back a ε d p) = p := by
  have m : 1 ≤ p.2.2/d := hy.1
  have h : cdf a ε (p.2.2/d) ∈ Ico (1/2) 1 := hi
  let t := cdf a ε (p.2.2/d) - 1/2
  have ht : t ∈ Icc 0 1 := ⟨sub_nonneg.mpr h.1,by unfold t; linarith [h.2]⟩
  have e : (back a ε d p).2.2 / d = quantile a ε t := mul_div_cancel_right₀ _ hd.ne'
  refine ⟨?_,?_,?_⟩
  · change (back a ε d p).2.2 / d ∈ DS5.Marks.band ε
    rw [e]; exact quantile_bounds a he ht
  · change cdf a ε ((back a ε d p).2.2/d) < 1/2
    rw [e,cdf_quantile a he ht.2]
    unfold t
    linarith [h.2]
  · simp only [shift,bump,raiseMark,e,cdf_quantile a he ht.2,t,sub_add_cancel,
      quantile_cdf a he m,div_mul_cancel₀ _ hd.ne']
    rfl

def down (W : Window a) (box : W.carrier = T ×ˢ (X ×ˢ bandAt ε d))
    (he : 0 < ε) (hd : 0 < d) : Switch W where
  L := high a ε d
  φ := back a ε d
  mL := high_meas a ε d
  mφ := measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (((reset_meas a ε).comp (show Measurable (fun p : Point => p.2.2/d) by fun_prop)).mul_const d))
  time := fun _ => rfl
  into := by
    intro p hp hi
    rw [box] at hp ⊢
    exact ⟨hp.1,hp.2.1,(send_point he hd hp.2.2 hi).1⟩

#print axioms back_price
#print axioms return_point
#print axioms send_point
end DS5.Push
