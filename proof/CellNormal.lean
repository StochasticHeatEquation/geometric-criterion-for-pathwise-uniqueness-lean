import CMCell
import Mathlib.MeasureTheory.Group.Prod

/-! Gaussian cell score without differentiation of the payoff.
The exceptional set for comparison is allowed to depend on the shift. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight
namespace DotCM.Cells
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}

theorem normal_int : Integrable (fun x : ℝ => x) normal :=
  memLp_one_iff_integrable.mp (memLp_id_gaussianReal' 1 (by norm_num))

theorem normal_pair {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C)
    (ho : ∀ᵐ x ∂normal, ∀ᵐ y ∂normal, x ≤ y → f y ≤ f x) :
    (∫ x, x * f x ∂normal) ≤ 0 := by
  have hg : Integrable f normal :=
    (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hb)
  have hxf := normal_int.mul_bdd hf.aestronglyMeasurable (ae_of_all _ hb)
  let Q := normal.prod normal
  let H := fun z : ℝ × ℝ => z.1 * f z.1 - z.1 * f z.2
  have i1 : Integrable (fun z : ℝ × ℝ => z.1 * f z.1) Q := hxf.comp_fst normal
  have i2 : Integrable (fun z : ℝ × ℝ => z.1 * f z.2) Q := normal_int.mul_prod hg
  have iH : Integrable H Q := i1.sub i2
  have hE : (∫ z, H z ∂Q) = ∫ x, x * f x ∂normal := by
    unfold H Q
    rw [integral_sub i1 i2,integral_prod_mul (fun x : ℝ => x) f,
      integral_prod _ i1]
    simp [normal,integral_id_gaussianReal]
  have hjoint : ∀ᵐ z ∂Q, z.1 ≤ z.2 → f z.2 ≤ f z.1 := by
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr ho
    simp only [imp_iff_not_or]
    exact (measurableSet_le measurable_fst measurable_snd).compl.union
      (measurableSet_le (hf.comp measurable_snd) (hf.comp measurable_fst))
  have hswap : ∀ᵐ z ∂Q, z.2 ≤ z.1 → f z.1 ≤ f z.2 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hjoint
  have hi : (∫ z, H z + H z.swap ∂Q) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [hjoint,hswap] with z h1 h2
    have he : H z + H z.swap = (z.1-z.2)*(f z.1-f z.2) := by simp only [H,Prod.fst_swap,Prod.snd_swap]; ring
    rw [he]
    rcases le_total z.1 z.2 with h|h
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr (h1 h))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr (h2 h))
  have iswp : Integrable (fun z : ℝ × ℝ => H z.swap) Q := iH.swap
  rw [integral_add iH iswp] at hi
  have eswp : (∫ z, H z.swap ∂Q) = ∫ z, H z ∂Q := integral_prod_swap H
  rw [eswp,hE] at hi
  linarith

/-- From a separate null set for every deterministic shift, obtain order
for almost every pair. No universal comparison event is used. -/
theorem pair_order {g : Ω × ℝ → ℝ} (hg : Measurable g)
    (ho : ∀ h : ℝ, 0 ≤ h → ∀ᵐ z ∂P.prod normal, g (z.1,z.2+h) ≤ g z) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂normal, ∀ᵐ y ∂normal, x ≤ y → g (ω,y) ≤ g (ω,x) := by
  have hs : ∀ᵐ z ∂P.prod normal, ∀ᵐ h : ℝ ∂volume,
      0 ≤ h → g (z.1,z.2+h) ≤ g z := by
    refine (Measure.ae_ae_comm ?_).mpr (ae_of_all _ fun h => ?_)
    · simp only [imp_iff_not_or]
      exact (measurableSet_le measurable_const measurable_snd).compl.union
        (measurableSet_le (hg.comp (measurable_fst.fst.prodMk
          (measurable_fst.snd.add measurable_snd))) (hg.comp measurable_fst))
    · by_cases hh : 0 ≤ h
      · exact (ho h hh).mono fun _ hx _ => hx
      · exact ae_of_all _ fun _ h' => (hh h').elim
  filter_upwards [Measure.ae_ae_of_ae_prod hs] with ω hω
  filter_upwards [hω] with x hx
  apply (gaussianReal_absolutelyContinuous 0 (v:=1) one_ne_zero).ae_le
  have hm := measurePreserving_add_left (volume : Measure ℝ) x
  rw [← hm.map_eq]
  refine (ae_map_iff hm.measurable.aemeasurable ?_).mpr ?_
  · simp only [imp_iff_not_or]
    exact (measurableSet_le measurable_const measurable_id).compl.union
      (measurableSet_le (hg.comp measurable_prodMk_left) measurable_const)
  · filter_upwards [hx] with h hh he
    exact hh (by simpa using he)

theorem normal_score (W : WhiteNoise P F) (B : NoiseSet) (hB : 0 < volume.real B.carrier)
    (G : NoiseRecord → ℝ) (hm : Measurable G) {C : ℝ} (hb : ∀ w, ‖G w‖ ≤ C)
    (ho : ∀ h : ℝ, 0 ≤ h → ∀ᵐ ω ∂P,
      G (translate (h • unitCell B) (totalWhite W ω)) ≤ G (totalWhite W ω)) :
    (∫ ω, W.value B ω * G (totalWhite W ω) ∂P) ≤ 0 := by
  let r := Real.sqrt (volume.real B.carrier)
  have hr0 : 0 < r := Real.sqrt_pos.mpr hB
  have hr := PathSpace.white_meas W
  have hl : GridLaw P (Limit.white W) := raw_grid_law W
  let Z : RandomL P := r⁻¹ • generatedWhite hr hl B
  have hz : (unitCell B,Z) ∈ graphSpace hr hl :=
    (graphSpace hr hl).smul_mem r⁻¹ (white_graph hr hl B)
  let X := replaceLine hr hl (unitCell B) Z
  have hX : Measurable X := measurable_replaceLine hr hl _ _
  have hL : (P.prod normal).map X = P.map (totalWhite W) :=
    line_law W hr hl (Or.inr (unitCell_norm B hB)) hz
  have he : ⟪ind B,unitCell B⟫ = r := by
    rw [cell_overlap,inter_self]
    exact (div_eq_iff hr0.ne').mpr (by simpa [r,← pow_two] using (Real.sq_sqrt hB.le).symm)
  have hcell : ∀ᵐ z ∂P.prod normal, X z B = r * z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (Lp.coeFn_smul r⁻¹ (generatedWhite hr hl B))] with z h
    simp only [X,replaceLine,he,Z,h,Pi.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ hr0.ne',
      sub_self,zero_add]
  have horder : ∀ h : ℝ, 0 ≤ h → ∀ᵐ z ∂P.prod normal, G (X (z.1,z.2+h)) ≤ G (X z) := by
    intro h hh
    have ha : ∀ᵐ w ∂P.map (totalWhite W), G (translate (h • unitCell B) w) ≤ G w :=
      (ae_map_iff (total_meas W).aemeasurable
        (measurableSet_le (hm.comp (measurable_translate _)) hm)).mpr (ho h hh)
    rw [← hL] at ha
    filter_upwards [ae_of_ae_map hX.aemeasurable ha] with z h'
    have e : X (z.1,z.2+h) = translate (h • unitCell B) (X z) := by
      funext A
      simp only [X,replaceLine,translate,real_inner_smul_right]
      ring
    rwa [e]
  let f := fun w : NoiseRecord => w B * G w
  have mf : Measurable f := (measurable_pi_apply B).mul hm
  change (∫ ω, f (totalWhite W ω) ∂P) ≤ 0
  rw [← integral_map (total_meas W).aemeasurable mf.aestronglyMeasurable,← hL,
    integral_map hX.aemeasurable mf.aestronglyMeasurable]
  have ig : Integrable (fun z => z.2 * G (X z)) (P.prod normal) := (normal_int.comp_snd P).mul_bdd (hm.comp hX).aestronglyMeasurable
    (ae_of_all _ fun z => hb (X z))
  have eq : (fun z => f (X z)) =ᵐ[P.prod normal] fun z => r * (z.2 * G (X z)) := by
    filter_upwards [hcell] with z e
    rw [show f (X z) = X z B * G (X z) from rfl,e,mul_assoc]
  rw [integral_congr_ae eq,integral_const_mul,integral_prod _ ig]
  apply mul_nonpos_of_nonneg_of_nonpos hr0.le
  apply integral_nonpos_of_ae
  filter_upwards [pair_order (hm.comp hX) horder] with ω hω
  exact normal_pair ((hm.comp hX).comp measurable_prodMk_left) (fun x => hb (X (ω,x))) hω

end DotCM.Cells

#check @DotCM.Cells.normal_score
#print axioms DotCM.Cells.normal_pair
#print axioms DotCM.Cells.pair_order
#print axioms DotCM.Cells.normal_score
