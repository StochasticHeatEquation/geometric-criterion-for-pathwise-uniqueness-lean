import Unified.DotTakeover.Group13AbsorbingConv
import Unified.DotTakeover.Group13AbsorbingCompact
import Unified.Local17.ScaledGenerator
import Unified.ConvMild

/-! Physical change of variables for the absorbed equation. No evaluation
of a Hilbert class at the terminal space-time pole occurs. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Tail SheTheorem
open Unified.Local17.Zoom Unified.Theory12.HAP
open scoped NNReal ENNReal Unified.Conv
noncomputable section

namespace Group13.Absorbing
open Unified.Local20.Window (coord_embedding affine_map)

variable {Ω : Type*} {T : ℝ≥0} (hT : 0 < T) (k x γ : ℝ)

def scaleStart (T : ℝ≥0) (k x : ℝ) (g : ℝ → ℝ) (z : ℝ) : ℝ :=
  (T:ℝ)^(-k) * g (x + Real.sqrt T*z)

def scaleSource (T : ℝ≥0) (k x γ : ℝ) (a : ℝ≥0 → Ω → ℝ → ℝ)
    (s : ℝ≥0) (w : Ω) (z : ℝ) : ℝ :=
  (T:ℝ)^(1-k*(1-γ)) * a (T*s) w (x + Real.sqrt T*z)

theorem aff_emb {c : ℝ} (hc : 0 < c) (x : ℝ) :
    MeasurableEmbedding (fun y => x+c*y) := by
  let e : ℝ ≃ᵐ ℝ :=
    { toFun := fun y => x+c*y
      invFun := fun y => (y-x)/c
      left_inv := by intro y; simp [hc.ne']
      right_inv := by intro y; simp only [mul_div_cancel₀ _ hc.ne',add_sub_cancel]
      measurable_toFun := by change Measurable (fun y : ℝ => x+c*y); fun_prop
      measurable_invFun := by change Measurable (fun y : ℝ => (y-x)/c); fun_prop }
  exact e.measurableEmbedding

include hT in
theorem scaleStart_int {g : ℝ → ℝ} (hg : Integrable g) :
    Integrable (scaleStart T k x g) := by
  have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)
  have hm : Integrable g ((volume : Measure ℝ).map (fun y => x+Real.sqrt T*y)) := by
    rw [affine_map hs x]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  exact ((aff_emb hs x).integrable_map_iff.mp hm).const_mul _

include hT in
theorem scaleStart_nonneg {g : ℝ → ℝ} (hp : 0 ≤ᵐ[volume] g) :
    0 ≤ᵐ[volume] scaleStart T k x g := by
  have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)
  have hm : ∀ᵐ y ∂(volume : Measure ℝ).map (fun y => x+Real.sqrt T*y), 0 ≤ g y := by
    rw [affine_map hs x]
    exact Measure.smul_absolutelyContinuous.ae_le hp
  filter_upwards [(aff_emb hs x).ae_map_iff.mp hm] with y hy
  exact mul_nonneg (Real.rpow_nonneg T.coe_nonneg _) hy

include hT in
theorem scaleSource_bounds {a : ℝ≥0 → Ω → ℝ → ℝ} {B : ℝ} {K : Set ℝ} (hK : IsCompact K)
    (ha : ∀ s w y, 0 ≤ a s w y ∧ a s w y ≤ B ∧ (y ∉ K → a s w y = 0)) :
    ∃ L : Set ℝ, IsCompact L ∧ ∀ s w y, 0 ≤ scaleSource T k x γ a s w y ∧
      scaleSource T k x γ a s w y ≤ (T:ℝ)^(1-k*(1-γ))*B ∧
      (y ∉ L → scaleSource T k x γ a s w y = 0) := by
  have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)
  refine ⟨(fun z => (z-x)/Real.sqrt T) '' K,hK.image (by fun_prop),?_⟩
  intro s w y
  obtain ⟨hl,hu,hz⟩ := ha (T*s) w (x+Real.sqrt T*y)
  have hq := Real.rpow_nonneg T.coe_nonneg (1-k*(1-γ))
  refine ⟨mul_nonneg hq hl,mul_le_mul_of_nonneg_left hu hq,fun h => ?_⟩
  have he : x+Real.sqrt T*y ∉ K :=
    fun hy => h ⟨_,hy,by simp [hs.ne']⟩
  rw [scaleSource,hz he,mul_zero]

include hT in
theorem heat_scale_raw (c r z : ℝ) (g : ℝ → ℝ) :
    (∫ y, heatKernel r (z-y) * (c * g (x+Real.sqrt T*y))) =
      c * ∫ q, heatKernel ((T:ℝ)*r) (x+Real.sqrt T*z-q) * g q := by
  have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)
  let f := fun q => heatKernel ((T:ℝ)*r) (x+Real.sqrt T*z-q) * g q
  have hm := (aff_emb hs x).integral_map (μ := volume) f
  rw [affine_map hs, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hs).le,
    smul_eq_mul] at hm
  calc
    _ = (c * Real.sqrt T) * ∫ y, f (x+Real.sqrt T*y) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      unfold f
      rw [heat_dilate hT r (z-y), show Real.sqrt T*(z-y) =
        x+Real.sqrt T*z-(x+Real.sqrt T*y) by ring]
      ring
    _ = _ := by
      rw [← hm]
      change _ = c * ∫ q, f q
      field_simp

include hT in
theorem heat_scale_start (g : ℝ → ℝ) (r z : ℝ) :
    heat r (scaleStart T k x g) z =
      (T:ℝ)^(-k) * heat ((T:ℝ)*r) g (x+Real.sqrt T*z) := by
  by_cases h : r = 0
  · simp [h,heat,scaleStart]
  rw [heat,ite_eq_right h,heat,ite_eq_right (mul_ne_zero (NNReal.coe_pos.mpr hT).ne' h)]
  exact heat_scale_raw hT x _ _ _ _

include hT in
theorem elapsed (r : ℝ) (f : ℝ → ℝ) :
    (∫ s in Ioc (0:ℝ) r, f ((T:ℝ)*s)) =
      (T:ℝ)⁻¹ * ∫ v in Ioc (0:ℝ) ((T:ℝ)*r), f v := by
  have ht := NNReal.coe_pos.mpr hT
  have hm := (aff_emb ht 0).integral_map (μ := volume.restrict (Ioc (0:ℝ) r)) f
  have he : (fun s => 0 + (T:ℝ)*s) ⁻¹' Ioc 0 ((T:ℝ)*r) = Ioc (0:ℝ) r := by
    ext s
    simp [mul_pos_iff_of_pos_left ht,mul_le_mul_iff_right₀ ht]
  rw [← he,← Measure.restrict_map (by fun_prop) measurableSet_Ioc,affine_map ht,
    Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (inv_pos.mpr ht).le,
    smul_eq_mul,he] at hm
  simpa only [zero_add] using hm.symm

def sink (γ : ℝ) (a : ℝ≥0 → Ω → ℝ → ℝ) (u : Paths.Field Ω)
    (w : Ω) (r z : ℝ) :=
  ∫ v in Ioc (0:ℝ) r, ∫ y, heatKernel (r-v) (z-y) *
    (a v.toNNReal w y * (u v.toNNReal w y : ℝ)^γ)

include hT in
theorem sink_scale (a : ℝ≥0 → Ω → ℝ → ℝ) (u : Paths.Field Ω)
    (w : Ω) (r z : ℝ) :
    sink γ (scaleSource T k x γ a) (field T k x u) w r z =
      (T:ℝ)^(-k) * sink γ a u w ((T:ℝ)*r) (x+Real.sqrt T*z) := by
  have ht := NNReal.coe_pos.mpr hT
  let g := fun (v y : ℝ) => a v.toNNReal w y * (u v.toNNReal w y : ℝ)^γ
  let f := fun v : ℝ => ∫ y, heatKernel ((T:ℝ)*r-v) (x+Real.sqrt T*z-y) * g v y
  have hc : (T:ℝ)^(1-k*(1-γ)) * ((T:ℝ)^(-k))^γ = (T:ℝ)*(T:ℝ)^(-k) := by
    rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht,
        show 1-k*(1-γ)+ -k*γ = 1 + -k by ring,Real.rpow_add ht,Real.rpow_one]
  calc
    _ = ((T:ℝ)*(T:ℝ)^(-k)) * ∫ v in Ioc (0:ℝ) r, f ((T:ℝ)*v) := by
      rw [sink,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with v
      unfold f
      rw [← mul_sub,← heat_scale_raw hT x]
      apply integral_congr_ae
      filter_upwards with y
      simp only [g,scaleSource,field_coe hT,Real.toNNReal_mul ht.le,Real.toNNReal_coe,
        Real.mul_rpow (Real.rpow_nonneg ht.le _) (NNReal.coe_nonneg _)]
      rw [← hc]
      ring
    _ = _ := by
      rw [elapsed hT r f]
      change _ = (T:ℝ)^(-k) * ∫ v in Ioc (0:ℝ) ((T:ℝ)*r), f v
      field_simp

def AbsorbedAt (T : ℝ≥0) (γ : ℝ) (g : ℝ → ℝ) (a : ℝ≥0 → Ω → ℝ → ℝ)
    (u : Paths.Field Ω) (w : Ω) (Y : Conv.Space) : Prop :=
  ∀ᵐ p ∂Clock.spaceTime T, (u p.1.toNNReal w p.2 : ℝ) =
    heat p.1 g p.2 - sink γ a u w p.1 p.2 + Y p

include hT in
theorem strip_map :
    (Clock.spaceTime 1).map (Unified.Local20.Window.coord T 0 x) = jac T • Clock.spaceTime T := by
  have ht := NNReal.coe_pos.mpr hT
  rw [Clock.spaceTime,Clock.spaceTime,NNReal.coe_one,Unified.Local20.Window.coord,
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),Unified.Local20.Window.time_map ht,
    affine_map (Real.sqrt_pos.mpr ht),Measure.prod_smul_left,Measure.prod_smul_right,
    smul_smul,← ENNReal.ofReal_mul (by positivity),zero_add]
  rfl

theorem absorbed_scale (g : ℝ → ℝ) (a : ℝ≥0 → Ω → ℝ → ℝ) (u : Paths.Field Ω)
    (w : Ω) (Y : Conv.Space) (h : AbsorbedAt T γ g a u w Y) :
    AbsorbedAt 1 γ (scaleStart T k x g) (scaleSource T k x γ a)
      (field T k x u) w (dilate hT k x Y) := by
  have ht := NNReal.coe_pos.mpr hT
  have hq : QuasiMeasurePreserving (Unified.Local20.Window.coord T 0 x) (Clock.spaceTime 1) (Clock.spaceTime T) :=
    ⟨(coord_embedding ht 0 x).measurable.aemeasurable, by
      rw [strip_map hT x]
      exact Measure.smul_absolutelyContinuous⟩
  have hle : Clock.spaceTime 1 ≤ volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  unfold AbsorbedAt at h ⊢
  filter_upwards [hq.ae h,ae_mono hle (dilate_ae hT k x Y)] with p hp hy
  rw [field_coe hT,heat_scale_start hT,sink_scale hT,hy]
  simp only [Unified.Local20.Window.coord,Prod.map,zero_add,Real.toNNReal_mul ht.le,Real.toNNReal_coe] at hp ⊢
  rw [hp]
  ring

theorem profile_scale {m : ℝ} (hp : 0 ≤ m) (h : 0 < T) :
    (T:ℝ)^k * (1+((T:ℝ)^(-k)*m)^γ) = (T:ℝ)^k + (T:ℝ)^(k*(1-γ))*m^γ := by
  have ht := NNReal.coe_pos.mpr h
  rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) hp,← Real.rpow_mul ht.le,mul_add,mul_one,
    ← mul_assoc,← Real.rpow_add ht,show k+ -k*γ = k*(1-γ) by ring]

theorem sink_nonneg {a : ℝ≥0 → Ω → ℝ → ℝ} (ha : ∀ s w y, 0 ≤ a s w y)
    (u : Paths.Field Ω) (w : Ω) (r z : ℝ) : 0 ≤ sink γ a u w r z :=
  integral_nonneg (fun v => integral_nonneg (fun y =>
    mul_nonneg (heatKernel_nonneg _ _)
      (mul_nonneg (ha _ _ _) (Real.rpow_nonneg (NNReal.coe_nonneg _) _))))

theorem absorbed_le {a : ℝ≥0 → Ω → ℝ → ℝ} (ha : ∀ s w y, 0 ≤ a s w y)
    {g : ℝ → ℝ} {u : Paths.Field Ω} {w : Ω} {Y : Conv.Space}
    (h : AbsorbedAt T γ g a u w Y) :
    ∀ᵐ p ∂Clock.spaceTime T, (u p.1.toNNReal w p.2 : ℝ) ≤ heat p.1 g p.2 + Y p := by
  filter_upwards [h] with p hp
  rw [hp]
  exact add_le_add (sub_le_self _ (sink_nonneg γ ha u w _ _)) le_rfl

include hT in
theorem terminal_unscale {M N : ℝ} (he : N = (T:ℝ)^(-k)*M) :
    ‖M‖ₑ = ENNReal.ofReal ((T:ℝ)^k) * ‖N‖ₑ := by
  have ht := NNReal.coe_pos.mpr hT
  have hp := Real.rpow_pos_of_pos ht k
  have hm : M = (T:ℝ)^k * N := by
    rw [he,Real.rpow_neg ht.le,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  rw [hm,Real.eNorm_eq_ofReal_abs,abs_mul,abs_of_pos hp,ENNReal.ofReal_mul hp.le,
    Real.eNorm_eq_ofReal_abs]

include hT in
theorem profile_return (g : ℝ → ℝ) (hp : 0 ≤ heat T g x) (C : ℝ≥0∞) :
    ENNReal.ofReal ((T:ℝ)^k) *
      (C * ENNReal.ofReal (1 + heat 1 (scaleStart T k x g) 0 ^ γ)) =
    C * ENNReal.ofReal ((T:ℝ)^k + (T:ℝ)^(k*(1-γ)) * heat T g x ^ γ) := by
  rw [mul_left_comm,← ENNReal.ofReal_mul (Real.rpow_nonneg T.coe_nonneg _),
    heat_scale_start hT,mul_one,mul_zero,add_zero,profile_scale k γ hp hT]

variable [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {g : Ω → ℝ → ℝ} {a : ℝ≥0 → Ω → ℝ → ℝ} {u : Paths.Field Ω}

include hT in
theorem changed_zero (F : Filtration ℝ≥0 m) : changed F hT 0 = F 0 := by
  change F (T*0) = F 0
  rw [mul_zero]

theorem scaleStart_meas
    (hg : Measurable[(F 0).prod (borel ℝ)] (Function.uncurry g)) :
    Measurable[((changed F hT) 0).prod (borel ℝ)]
      (Function.uncurry (fun w => scaleStart T k x (g w))) := by
  rw [changed_zero hT]
  have hz : Measurable (fun y : ℝ => x+Real.sqrt T*y) := by fun_prop
  exact measurable_const.mul (hg.comp (measurable_id.prodMap hz))

theorem scaleSource_pred (ha : Pred F a) :
    Pred (changed F hT) (scaleSource T k x γ a) := by
  have hz : Measurable (fun y : ℝ => x+Real.sqrt T*y) := by fun_prop
  exact measurable_const.mul (Measurable.comp ha ((Unified.Local17.Zoom.predictable F hT).prodMap hz))

variable [IsProbabilityMeasure P]

/-- Transfer only a unit-time conditional first-moment estimate to physical
time. No global moment assumption on the random initial density. -/
theorem unit_return {C : ℝ≥0∞} {M N : Ω → ℝ}
    (hp : ∀ᵐ w ∂P, 0 ≤ᵐ[volume] g w)
    (he : ∀ᵐ w ∂P, N w = (T:ℝ)^(-k)*M w)
    (hb : P⁻[fun w => ‖N w‖ₑ | changed F hT 0] ≤ᵐ[P]
      fun w => C * ENNReal.ofReal (1 + heat 1 (scaleStart T k x (g w)) 0 ^ γ)) :
    P⁻[fun w => ‖M w‖ₑ | F 0] ≤ᵐ[P] fun w =>
      C * noiseProfile k γ T (heat T (g w) x) := by
  rw [changed_zero hT] at hb
  have hm : (fun w => ‖M w‖ₑ) =ᵐ[P] ENNReal.ofReal ((T:ℝ)^k) • (fun w => ‖N w‖ₑ) := by
    filter_upwards [he] with w hw using terminal_unscale hT k hw
  have hs := condLExp_smul' (mΩ := F 0) (P := P) (fun w => ‖N w‖ₑ)
    (show ENNReal.ofReal ((T:ℝ)^k) ≠ ∞ from ENNReal.ofReal_ne_top)
  filter_upwards [hp,hb,condLExp_congr_ae (mΩ := F 0) hm,hs] with w hw hi ht hz
  rw [ht,hz,Pi.smul_apply,smul_eq_mul]
  exact (mul_le_mul_right hi _).trans_eq
    (profile_return hT k x γ (g w) (heat_nonneg_start hw (NNReal.coe_pos.mpr hT) x) C)

variable [F.IsComplete P] [F.IsRightContinuous] {α : Index} {S : Set Point}
    {D : MarkedPRM α P F} {W : WhiteNoise P F} {M : ℝ≥0 → Ω → Conv.Space}

theorem physical_white (hu : Paths.PredictableField F.predictable u) (hg : 0 ≤ γ)
    (hγ : γ < 1)
    (hf : ∀ᵐ w ∂P, (∫⁻ p, Clock.power u (2*γ) w p ∂Clock.spaceTime T) ≠ ∞)
    {hm : ∀ᵐ w ∂P, clock 2 0 T (Conv.integrand T γ u) w ≠ ∞}
    (j : Walsh W Conv.basis (Conv.integrand_pred hu T γ) hm M)
    (h : ∀ᵐ w ∂P, AbsorbedAt T γ (g w) a u w (M T w)) :
    let d := Unified.Local17.Physical.powerIndex 2 γ
    ∃ N, Walsh (noise W hT x) Conv.basis
      (Conv.integrand_pred (field_predictable hT d x hu) 1 γ)
      (conv_clock_zoom hT d x hu (by norm_num) hg hf) N ∧
      (∀ᵐ w ∂P, AbsorbedAt 1 γ (scaleStart T d x (g w)) (scaleSource T d x γ a)
        (field T d x u) w (N 1 w)) := by
  intro d
  have bal : d*(2-2*γ) = (3-2)/2 := Unified.Local17.Rescale.scalingBalance (by norm_num) hγ
  obtain ⟨N,jn,hn⟩ := walsh_conv_zoom hT d x hu hg bal hf j
  refine ⟨N,jn,?_⟩
  filter_upwards [h,hn] with w hw he
  rw [he]
  exact absorbed_scale hT d x γ _ _ _ _ _ hw

theorem physical_jump (hu : Paths.PredictableField F.predictable u) (hg : 0 ≤ γ)
    (hγ : γ < 1) (hS : MeasurableSet S)
    (hf : ∀ᵐ w ∂P, (∫⁻ p, Clock.power u (α.val*γ) w p ∂Clock.spaceTime T) ≠ ∞)
    (j : Jump Conv.basis D (Conv.integrand T γ u) 0 T S M)
    (h : ∀ᵐ w ∂P, AbsorbedAt T γ (g w) a u w (M T w)) :
    let d := Unified.Local17.Physical.powerIndex α.val γ
    ∃ N, Jump Conv.basis (Unified.Local17.Zoom.Jump.scaledPRM D hT x)
      (Conv.integrand 1 γ (field T d x u)) 0 1 (zoomBand α T x S) N ∧
      (∀ᵐ w ∂P, AbsorbedAt 1 γ (scaleStart T d x (g w)) (scaleSource T d x γ a)
        (field T d x u) w (N 1 w)) := by
  intro d
  have bal : d*(α.val-α.val*γ) = (3-α.val)/2 :=
    Unified.Local17.Rescale.scalingBalance (zero_lt_one.trans α.property.1) hγ
  obtain ⟨N,jn,hn⟩ := jump_conv_zoom hT d x hu hg bal hS hf j
  refine ⟨N,jn,?_⟩
  filter_upwards [h,hn] with w hw he
  rw [he 1,mul_one]
  exact absorbed_scale hT d x γ _ _ _ _ _ hw

end Group13.Absorbing

#check Group13.Absorbing.physical_white
#check Group13.Absorbing.physical_jump
#check Group13.Absorbing.unit_return
#print axioms Group13.Absorbing.scaleStart_int
#print axioms Group13.Absorbing.scaleStart_meas
#print axioms Group13.Absorbing.scaleSource_pred
#print axioms Group13.Absorbing.scaleSource_bounds
#print axioms Group13.Absorbing.sink_scale
#print axioms Group13.Absorbing.absorbed_scale
#print axioms Group13.Absorbing.unit_return
#print axioms Group13.Absorbing.physical_white
#print axioms Group13.Absorbing.physical_jump
