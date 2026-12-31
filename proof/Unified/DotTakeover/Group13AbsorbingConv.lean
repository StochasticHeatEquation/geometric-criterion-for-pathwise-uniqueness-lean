import Unified.DotTakeover.Group13AbsorbingScalar
import Unified.ConvIntegrand

/-! The dilation on the full unweighted spacetime L² space is obtained
by composition with the affine coordinate map. All evaluations of L²
classes occur through a.e. identities, never through fixed point reads. -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified Unified.Stable Unified.Tail SheTheorem
open Unified.Local17.Zoom Unified.Local17.Zoom.Jump
open scoped NNReal ENNReal InnerProductSpace Unified.Conv
noncomputable section

namespace Group13.Absorbing
open Unified.Local20.Window (coord_embedding affine_map)
open Unified.Local17.Zoom (field field_coe)
variable {T : ℝ≥0} (hT : 0 < T) (k x : ℝ)

def jac (T : ℝ≥0) := ENNReal.ofReal ((T:ℝ)⁻¹ * (Real.sqrt T)⁻¹)

include hT in
theorem full_map :
    MeasurePreserving (Unified.Local20.Window.coord T 0 x) volume (jac T • (volume : Measure (ℝ × ℝ))) := by
  have ht := NNReal.coe_pos.mpr hT
  refine ⟨(coord_embedding ht 0 x).measurable,?_⟩
  rw [Measure.volume_eq_prod ℝ ℝ, Unified.Local20.Window.coord, ← Measure.map_prod_map _ _ (by fun_prop)
    (by fun_prop), affine_map ht 0, affine_map (Real.sqrt_pos.mpr ht) x,
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,← ENNReal.ofReal_mul (by positivity)]
  rfl

include hT in
theorem full_ae {R : ℝ × ℝ → Prop} (h : ∀ᵐ p ∂volume, R p) :
    ∀ᵐ p ∂volume, R (Unified.Local20.Window.coord T 0 x p) :=
  (full_map hT x).quasiMeasurePreserving.ae (Measure.smul_absolutelyContinuous.ae_le h)

include hT in
theorem full_mem (f : Conv.Space) :
    MemLp ((f : ℝ × ℝ → ℝ) ∘ Unified.Local20.Window.coord T 0 x) 2 volume :=
  ((Lp.memLp f).smul_measure (show jac T ≠ ∞ from ENNReal.ofReal_ne_top)).comp_measurePreserving
    (full_map hT x)

def fullPull (f : Conv.Space) : Conv.Space := (full_mem hT x f).toLp _

theorem fullPull_ae (f : Conv.Space) :
    fullPull hT x f =ᵐ[volume] ((f : ℝ × ℝ → ℝ) ∘ Unified.Local20.Window.coord T 0 x) :=
  (full_mem hT x f).coeFn_toLp

def pullLinear : Conv.Space →ₗ[ℝ] Conv.Space where
  toFun := fullPull hT x
  map_add' f g := by
    apply Lp.ext
    filter_upwards [fullPull_ae hT x (f+g),fullPull_ae hT x f,fullPull_ae hT x g,
      Lp.coeFn_add (fullPull hT x f) (fullPull hT x g),
      full_ae hT x (Lp.coeFn_add f g)] with p ha hb hc hd he
    rw [ha,hd,Pi.add_apply,hb,hc]
    exact he
  map_smul' c f := by
    change fullPull hT x (c • f) = c • fullPull hT x f
    apply Lp.ext
    filter_upwards [fullPull_ae hT x (c • f),fullPull_ae hT x f,
      Lp.coeFn_smul c (fullPull hT x f),full_ae hT x (Lp.coeFn_smul c f)] with p ha hb hc hd
    rw [ha,hc,Pi.smul_apply,hb]
    exact hd

theorem fullPull_norm (f : Conv.Space) :
    ‖fullPull hT x f‖ = (jac T ^ (1 / (2:ℝ≥0∞)).toReal).toReal * ‖f‖ := by
  have hp : jac T ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr (NNReal.coe_pos.mpr hT))
      (inv_pos.mpr (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT))))).ne'
  have hm := (Lp.memLp f).smul_measure (show jac T ≠ ∞ from ENNReal.ofReal_ne_top)
  rw [fullPull,Lp.norm_toLp,eLpNorm_comp_measurePreserving hm.aestronglyMeasurable (full_map hT x),
    eLpNorm_smul_measure_of_ne_zero hp,smul_eq_mul,ENNReal.toReal_mul,
    ← Lp.eNorm_def,toReal_eNorm]

def pullContinuous : Conv.Space →L[ℝ] Conv.Space :=
  (pullLinear hT x).mkContinuous (jac T ^ (1 / (2:ℝ≥0∞)).toReal).toReal
    (fun f => (fullPull_norm hT x f).le)

def dilate : Conv.Space →L[ℝ] Conv.Space := (T:ℝ)^(-k) • pullContinuous hT x

theorem dilate_ae (f : Conv.Space) :
    dilate hT k x f =ᵐ[volume] fun p => (T:ℝ)^(-k) * f (Unified.Local20.Window.coord T 0 x p) := by
  change ((T:ℝ)^(-k) • fullPull hT x f : Conv.Space) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul ((T:ℝ)^(-k)) (fullPull hT x f),fullPull_ae hT x f]
    with p hp hq
  rw [hp,Pi.smul_apply,hq]
  rfl

include hT in
theorem heat_dilate (r z : ℝ) :
    heatKernel r z = Real.sqrt T * heatKernel ((T:ℝ)*r) (Real.sqrt T*z) := by
  have ht := NNReal.coe_pos.mpr hT
  have hs := Real.sqrt_pos.mpr ht
  by_cases h : 0 < r
  · rw [heatKernel, ite_eq_left h, heatKernel, ite_eq_left (mul_pos ht h),
      show 2 * Real.pi * ((T:ℝ)*r) = (T:ℝ)*(2 * Real.pi * r) by ring,
      Real.sqrt_mul ht.le, mul_pow, Real.sq_sqrt ht.le,
      show -((T:ℝ)*z^2) / (2*((T:ℝ)*r)) = -(z^2) / (2*r) by field_simp,
      mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  · simp [heatKernel,h,mul_pos_iff_of_pos_left ht]

theorem dilate_atom_read (v : ℝ≥0) (y : ℝ) {f g : Conv.Space}
    (hf : f =ᵐ[volume] fun p => if (v:ℝ) < p.1 ∧ p.1 < (T:ℝ)
      then heatKernel (p.1-v) (y-p.2) else 0)
    (hg : g =ᵐ[volume] fun p => if ((v/T:ℝ≥0):ℝ) < p.1 ∧ p.1 < ((1:ℝ≥0):ℝ)
      then heatKernel (p.1-((v/T:ℝ≥0):ℝ)) ((y-x)/Real.sqrt T-p.2) else 0) :
    dilate hT k x f = ((T:ℝ)^(-k)/Real.sqrt T) • g := by
  have ht := NNReal.coe_pos.mpr hT
  have hs := Real.sqrt_pos.mpr ht
  apply Lp.ext
  filter_upwards [dilate_ae hT k x f, full_ae hT x hf,
    Lp.coeFn_smul ((T:ℝ)^(-k)/Real.sqrt T) g,hg] with p ha hb hc hd
  rw [ha,hb,hc,Pi.smul_apply,smul_eq_mul,hd]
  have he : (v:ℝ) < (Unified.Local20.Window.coord T 0 x p).1 ∧ (Unified.Local20.Window.coord T 0 x p).1 < (T:ℝ) ↔
      ((v/T:ℝ≥0):ℝ) < p.1 ∧ p.1 < ((1:ℝ≥0):ℝ) := by
    simp only [Unified.Local20.Window.coord,Prod.map,zero_add,NNReal.coe_div,NNReal.coe_one]
    rw [div_lt_iff₀ ht,mul_lt_iff_lt_one_right ht,mul_comm p.1]
  by_cases hx : ((v/T:ℝ≥0):ℝ) < p.1 ∧ p.1 < ((1:ℝ≥0):ℝ)
  · rw [ite_eq_left (he.mpr hx),ite_eq_left hx]
    simp only [Unified.Local20.Window.coord,Prod.map,zero_add,NNReal.coe_div]
    rw [heat_dilate hT (p.1-(v:ℝ)/T) ((y-x)/Real.sqrt T-p.2),
      show (T:ℝ)*(p.1-(v:ℝ)/T) = T*p.1-v by field_simp,
      show Real.sqrt T*((y-x)/Real.sqrt T-p.2) = y-(x+Real.sqrt T*p.2) by field_simp; ring]
    field_simp
  · rw [ite_eq_right (mt he.mp hx),ite_eq_right hx,mul_zero,mul_zero]

variable {Ω : Type*} {a : Index} {γ : ℝ}

/- Clock of the coefficient itself on the unit strip. -/
include hT in
theorem coefficient_scale {j : ℝ} (hj : 0 ≤ j) (u : Paths.Field Ω) (w : Ω) :
    (∫⁻ p, Clock.power (field T k x u) j w p ∂Clock.spaceTime 1) =
      ENNReal.ofReal ((T:ℝ)^(-k)) ^ j *
        (jac T * ∫⁻ p, Clock.power u j w p ∂Clock.spaceTime T) := by
  have ht := NNReal.coe_pos.mpr hT
  have hmap : (Clock.spaceTime 1).map (Unified.Local20.Window.coord T 0 x) = jac T • Clock.spaceTime T := by
    rw [Clock.spaceTime, Clock.spaceTime, NNReal.coe_one, Unified.Local20.Window.coord,
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Unified.Local20.Window.time_map ht, affine_map (Real.sqrt_pos.mpr ht),
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul (by positivity), zero_add]
    rfl
  have hf : ENNReal.ofReal ((T:ℝ)^(-k)) ^ j ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg hj ENNReal.ofReal_ne_top).ne
  rw [← smul_eq_mul (jac T), ← lintegral_smul_measure,
    ← hmap, (coord_embedding ht 0 x).lintegral_map,
    ← lintegral_const_mul' _ _ hf]
  apply lintegral_congr
  intro p
  simp only [Clock.power, field, ENNReal.coe_mul,
    Unified.Local20.Window.coord, Prod.map,zero_add,Real.toNNReal_mul ht.le,Real.toNNReal_coe]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hj]
  rfl

def convFactor (T : ℝ≥0) (k γ : ℝ) := (T:ℝ)^k * poleFactor T k γ

include hT in
theorem convFactor_jump (bal : k*(a.val-a.val*γ) = (3-a.val)/2) :
    convFactor T k γ = markUnit a T := by
  have ht := NNReal.coe_pos.mpr hT
  have hm := mark_unit_pos a hT
  apply mul_right_cancel₀ (inv_ne_zero hm.ne')
  rw [convFactor,mul_assoc,jumpFactor hT bal,mul_inv_cancel₀ hm.ne',
    Real.rpow_neg ht.le,mul_inv_cancel₀ (Real.rpow_pos_of_pos ht k).ne']

include hT in
theorem convFactor_white (bal : k*(2-2*γ) = (3-2)/2) :
    factor T * convFactor T k γ = 1 := by
  have ht := NNReal.coe_pos.mpr hT
  rw [convFactor,mul_left_comm,whiteFactor hT bal,Real.rpow_neg ht.le,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos ht k).ne']

include hT in
theorem coefficient_conv (γ : ℝ) (r : ℝ≥0) :
    ((T:ℝ)^(-k) * (r:ℝ))^γ =
      convFactor T k γ * ((r:ℝ)^γ * ((T:ℝ)^(-k)/Real.sqrt T)) := by
  have ht := NNReal.coe_pos.mpr hT
  have hs := Real.sqrt_pos.mpr ht
  rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) r.coe_nonneg,convFactor,poleFactor,
    Real.rpow_neg ht.le]
  have hp := Real.rpow_pos_of_pos ht k
  field_simp

theorem atom_dilate (v : ℝ≥0) (y : ℝ) :
    dilate hT k x (Conv.atom T v y) =
      ((T:ℝ)^(-k)/Real.sqrt T) • Conv.atom 1 (v/T) ((y-x)/Real.sqrt T) :=
  dilate_atom_read hT k x v y (Conv.atom_ae T v y) (Conv.atom_ae 1 (v/T) _)

theorem input_dilate (u : Paths.Field Ω) (γ : ℝ) (s : ℝ≥0) (w : Ω) (z : ℝ) :
    Conv.integrand 1 γ (field T k x u) s w z =
      convFactor T k γ • dilate hT k x
        (Conv.integrand T γ u (T*s) w (x+Real.sqrt T*z)) := by
  have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)
  simp only [Conv.integrand,field_coe hT,map_smul,atom_dilate,smul_smul,
    mul_div_cancel_left₀ _ hT.ne',add_sub_cancel_left,mul_div_cancel_left₀ _ hs.ne',
    coefficient_conv hT k]

theorem white_conv_input (u : Paths.Field Ω) (γ : ℝ) (b : Conv.Space)
    (s : ℝ≥0) (w : Ω) (z : ℝ) :
    ⟪b,Tail.window 0 1 (Conv.integrand 1 γ (field T k x u)) s w z⟫_ℝ =
      convFactor T k γ * ⟪(dilate hT k x).adjoint b,
        Tail.window 0 T (Conv.integrand T γ u) (T*s) w (x+Real.sqrt T*z)⟫_ℝ := by
  have he : T*s ∈ Ioc 0 T ↔ s ∈ Ioc 0 1 := by
    simp [mul_pos_iff_of_pos_left hT,mul_le_iff_le_one_right hT]
  simp only [Tail.window,he,input_dilate hT k x]
  split
  · rw [real_inner_smul_right,ContinuousLinearMap.adjoint_inner_left]
  · simp

theorem jump_conv_input (bal : k*(a.val-a.val*γ) = (3-a.val)/2)
    (u : Paths.Field Ω) (b : Conv.Space) (S : Set Point) :
    back a T x (markedSlice (fun w s y =>
        ⟪b,Conv.integrand 1 γ (field T k x u) s w y⟫_ℝ) 0 1 (zoomBand a T x S)) =
      markedSlice (fun w s y =>
        ⟪(dilate hT k x).adjoint b,Conv.integrand T γ u s w y⟫_ℝ) 0 T S := by
  funext z
  have ht : rescale a T x z.2 ∈ zoomBand a T x S ∩ Prod.fst ⁻¹' Ioc 0 1 ↔
      z.2 ∈ S ∩ Prod.fst ⁻¹' Ioc 0 T := by
    rw [mem_inter_iff,zoomBand_mem hT]
    simp [rescale,Prod.map,div_le_iff₀ hT,lt_div_iff₀ hT]
  by_cases hz : z.2 ∈ S ∩ Prod.fst ⁻¹' Ioc 0 T
  · have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)
    have hm := mark_unit_pos a hT
    have he : max (z.2.2.2 / markUnit a T) 0 = (markUnit a T)⁻¹ * max z.2.2.2 0 := by
      rw [div_eq_inv_mul,mul_max_of_nonneg _ _ (inv_pos.mpr hm).le,mul_zero]
    simp only [back,markedSlice,indicator_of_mem (ht.mpr hz),indicator_of_mem hz]
    simp only [rescale,Prod.map,input_dilate hT k x,mul_div_cancel₀ _ hT.ne',
      mul_div_cancel₀ _ hs.ne',add_sub_cancel,he,real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_left,convFactor_jump hT k bal]
    field_simp
  · simp only [back,markedSlice,indicator_of_notMem (mt ht.mp hz),indicator_of_notMem hz]

variable [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} {α : ℝ}

include hT in
theorem conv_clock_zoom (hu : Paths.PredictableField F.predictable u)
    (hα : 0 < α) (hg : 0 ≤ γ)
    (hf : ∀ᵐ w ∂P, (∫⁻ p, Clock.power u (α*γ) w p ∂Clock.spaceTime T) ≠ ∞) :
    ∀ᵐ w ∂P, clock α 0 1 (Conv.integrand 1 γ (field T k x u)) w ≠ ∞ := by
  have h := field_predictable hT k x hu
  filter_upwards [hf] with w hw
  apply Conv.integrand_clock h hα
  rw [coefficient_scale hT k x (mul_nonneg hα.le hg)]
  exact ENNReal.mul_ne_top
    (ENNReal.rpow_lt_top_of_nonneg (mul_nonneg hα.le hg) ENNReal.ofReal_ne_top).ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw)

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {ι : Type*} [Countable ι] {b : HilbertBasis ι ℝ Conv.Space}
    {W : WhiteNoise P F} {D : MarkedPRM a P F} {S : Set Point}
    {M : ℝ≥0 → Ω → Conv.Space}

/-- Dilate the whole unweighted L²-valued Walsh convolution. -/
theorem walsh_conv_zoom (hu : Paths.PredictableField F.predictable u)
    (hg : 0 ≤ γ) (bal : k*(2-2*γ) = (3-2)/2)
    (hf : ∀ᵐ w ∂P, (∫⁻ p, Clock.power u (2*γ) w p ∂Clock.spaceTime T) ≠ ∞)
    {hm : ∀ᵐ w ∂P, clock 2 0 T (Conv.integrand T γ u) w ≠ ∞}
    (j : Walsh W b (Conv.integrand_pred hu T γ) hm M) :
    ∃ N, Walsh (noise W hT x) b (Conv.integrand_pred (field_predictable hT k x hu) 1 γ)
      (conv_clock_zoom hT k x hu (by norm_num) hg hf) N ∧
      (∀ᵐ w ∂P, N 1 w = dilate hT k x (M T w)) := by
  have hz := conv_clock_zoom hT k x hu (by norm_num) hg hf
  obtain ⟨N,jz⟩ := walsh_exists b (noise W hT x)
    (Conv.integrand_pred (field_predictable hT k x hu) 1 γ) hz
  refine ⟨N,jz,?_⟩
  have hc (i : ι) : ∀ᵐ w ∂P, ⟪b i,N 1 w⟫_ℝ = ⟪b i,dilate hT k x (M T w)⟫_ℝ := by
    obtain ⟨p,l,hp⟩ := j.scalarize ((dilate hT k x).adjoint (b i))
    obtain ⟨q,r,hq⟩ := jz.scalarize (b i)
    have he := local_zoom W hT (white_conv_input hT k x u γ (b i)) p l q r 1
    rw [convFactor_white hT k bal,mul_one] at he
    filter_upwards [he,hp,hq] with w hw ho hn
    have hw' : localIntegral (noise W hT x) q r 1 w = localIntegral W p l T w := by simpa only [one_mul] using hw
    rw [← ContinuousLinearMap.adjoint_inner_left,ho T,hn 1,hw']
  filter_upwards [ae_all_iff.mpr hc] with w hw
  apply b.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,hw i]

/-- The compensated integral is transported on exactly the image band.
The clock used to construct the new integral is derived from ∫ u^j. -/
theorem jump_conv_zoom (hu : Paths.PredictableField F.predictable u)
    (hg : 0 ≤ γ) (bal : k*(a.val-a.val*γ) = (3-a.val)/2) (hS : MeasurableSet S)
    (hf : ∀ᵐ w ∂P, (∫⁻ p, Clock.power u (a.val*γ) w p ∂Clock.spaceTime T) ≠ ∞)
    (j : Jump b D (Conv.integrand T γ u) 0 T S M) :
    ∃ N, Jump b (scaledPRM D hT x) (Conv.integrand 1 γ (field T k x u)) 0 1
      (zoomBand a T x S) N ∧ (∀ᵐ w ∂P, ∀ t, N t w = dilate hT k x (M (T*t) w)) := by
  have ha := zero_lt_one.trans a.property.1
  have hp := Conv.integrand_pred hu T γ
  have hq := Conv.integrand_pred (field_predictable hT k x hu) 1 γ
  have hm : ∀ᵐ w ∂P, clock a.val 0 T (Conv.integrand T γ u) w ≠ ∞ := by
    filter_upwards [hf] with w hw using Conv.integrand_clock hu ha hw
  have hz := conv_clock_zoom hT k x hu ha hg hf
  have hB := zoomBand_meas a T x hS
  obtain ⟨N,jz⟩ := Tail.jump_exists b (scaledPRM D hT x) hq hB hz
  refine ⟨N,jz,?_⟩
  have hc (i : ι) : ∀ᵐ w ∂P, ∀ t, ⟪b i,N t w⟫_ℝ =
      ⟪b i,dilate hT k x (M (T*t) w)⟫_ℝ := by
    have hi := j.scalarize hp hS hm ((dilate hT k x).adjoint (b i))
    have hj := jz.scalarize hq hB hz (b i)
    rw [← jump_conv_input hT k x bal u (b i) S] at hi
    filter_upwards [compensated_scale hT hi hj] with w hw t
    rw [← ContinuousLinearMap.adjoint_inner_left]
    simpa only [mul_div_cancel_left₀ _ hT.ne'] using (hw (T*t)).symm
  filter_upwards [ae_all_iff.mpr hc] with w hw t
  apply b.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,hw i t]

end Group13.Absorbing

#check Group13.Absorbing.walsh_conv_zoom
#check Group13.Absorbing.jump_conv_zoom
#print axioms Group13.Absorbing.full_map
#print axioms Group13.Absorbing.dilate_ae
#print axioms Group13.Absorbing.atom_dilate
#print axioms Group13.Absorbing.input_dilate
#print axioms Group13.Absorbing.conv_clock_zoom
#print axioms Group13.Absorbing.walsh_conv_zoom
#print axioms Group13.Absorbing.jump_conv_zoom
