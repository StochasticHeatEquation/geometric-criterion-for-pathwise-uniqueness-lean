import Unified.Local20.WindowStart
import Unified.Paths

/-! The physical slab and residual clock of local-error.tex at 25b7dffd.
The start s can depend on the sample. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
abbrev Plane := ℝ × ℝ

def coord (h s x : ℝ) : Plane → Plane :=
  Prod.map (fun r => s+h*r) (fun y => x+Real.sqrt h*y)

def physical (h s : ℝ) : Measure Plane :=
  (volume.restrict (Ioc s (s+h))).prod volume

variable {h : ℝ}

theorem affine_map {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Measure.map (fun z => x+a*z) volume = ENNReal.ofReal a⁻¹ • volume := by
  rw [show (fun z => x+a*z) = (x+·) ∘ (a*·) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop),Real.map_volume_mul_left ha.ne',
    Measure.map_smul (hf := by fun_prop),(measurePreserving_add_left volume x).map_eq,
    abs_of_pos (inv_pos.mpr ha)]

theorem time_map (hh : 0 < h) (s : ℝ) :
    (volume.restrict (Ioc (0:ℝ) 1)).map (fun t => s+h*t) =
      ENNReal.ofReal h⁻¹ • volume.restrict (Ioc s (s+h)) := by
  have he : (fun t => s+h*t) ⁻¹' Ioc s (s+h) = Ioc (0:ℝ) 1 := by
    ext t
    simp [mul_pos_iff_of_pos_left hh,mul_le_iff_le_one_right hh]
  rw [← he,← Measure.restrict_map (by fun_prop) measurableSet_Ioc,
    affine_map hh,Measure.restrict_smul]

theorem coord_map (hh : 0 < h) (s x : ℝ) :
    slab.map (coord h s x) =
      ENNReal.ofReal (h⁻¹ * (Real.sqrt h)⁻¹) • physical h s := by
  rw [slab_eq,coord,← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    time_map hh,affine_map (Real.sqrt_pos.mpr hh),Measure.prod_smul_left,
    Measure.prod_smul_right,smul_smul,← ENNReal.ofReal_mul (by positivity)]
  rfl

theorem coord_embedding (hh : 0 < h) (s x : ℝ) : MeasurableEmbedding (coord h s x) := by
  let e : Plane ≃ᵐ Plane :=
    { toFun := coord h s x
      invFun := fun p => ((p.1-s)/h,(p.2-x)/Real.sqrt h)
      left_inv := by intro p; simp [coord,hh.ne',(Real.sqrt_pos.mpr hh).ne']
      right_inv := by
        intro p
        simp only [coord,Prod.map_apply,mul_div_cancel₀ _ hh.ne',
          mul_div_cancel₀ _ (Real.sqrt_pos.mpr hh).ne',add_sub_cancel,Prod.mk.eta]
      measurable_toFun := by change Measurable (coord h s x); unfold coord; fun_prop
      measurable_invFun := by
        change Measurable (fun p : Plane => ((p.1-s)/h,(p.2-x)/Real.sqrt h))
        fun_prop }
  exact e.measurableEmbedding

theorem coord_integral (hh : 0 < h) (s x : ℝ) (f : Field) :
    (∫ z, f (coord h s x z) ∂slab) =
      h⁻¹ * (Real.sqrt h)⁻¹ * ∫ y, f y ∂physical h s := by
  rw [← (coord_embedding hh s x).integral_map f,coord_map hh,
    integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]

variable {Ω : Type*}

def val (u : Paths.Field Ω) (ω : Ω) (p : Plane) : ℝ := u p.1.toNNReal ω p.2
def height (u : Paths.Field Ω) (h k : ℝ) (s : Ω → ℝ) (x : ℝ) (ω : Ω) (p : Plane) :=
  h ^ (-k) * val u ω (coord h (s ω) x p)
def slope (γ B a b : ℝ) := min B ((a ^ γ - b ^ γ) / (a-b))
def coeff (γ B : ℝ) (U V : Ω → Field) (ω : Ω) (p : Plane) := slope γ B (U ω p) (V ω p)
def rem (γ B : ℝ) (U V : Ω → Field) (ω : Ω) (p : Plane) :=
  U ω p ^ γ - V ω p ^ γ - coeff γ B U V ω p * (U ω p - V ω p)

def rawClock (u v : Paths.Field Ω) (a γ B k h : ℝ) (s : Ω → ℝ) (x : ℝ) (ω : Ω) :=
  let U := height u h k s x ω
  let V := height v h k s x ω
  ∫ p, heatKernel (4-2*p.1) p.2 ^ a *
    |U p ^ γ - V p ^ γ - slope γ B (U p) (V p) * (U p - V p)| ^ a ∂slab

theorem clock_eq (u v : Paths.Field Ω) (a γ B k h : ℝ) (s : Ω → ℝ) (x : ℝ) :
    residualClock a (rem γ B (height u h k s x) (height v h k s x)) =
      rawClock u v a γ B k h s x := rfl

def originalR (u v : Paths.Field Ω) (γ B k h : ℝ) (ω : Ω) (p : Plane) :=
  val u ω p ^ γ - val v ω p ^ γ -
    h ^ (k*γ-k) * slope γ B (h^(-k)*val u ω p) (h^(-k)*val v ω p) *
      (val u ω p-val v ω p)

theorem rem_scale (u v : Paths.Field Ω) (hh : 0 < h) (γ B k : ℝ)
    (s : Ω → ℝ) (x : ℝ) (ω : Ω) (p : Plane) :
    rem γ B (height u h k s x) (height v h k s x) ω p =
      h ^ (-k*γ) * originalR u v γ B k h ω (coord h (s ω) x p) := by
  have hn (f : Paths.Field Ω) (q : Plane) : 0 ≤ val f ω q := NNReal.coe_nonneg _
  have hs : h ^ (-k*γ) * h ^ (k*γ-k) = h ^ (-k) := by
    rw [← Real.rpow_add hh,show -k*γ + (k*γ-k) = -k by ring]
  unfold rem coeff height originalR
  rw [Real.mul_rpow (by positivity) (hn u _),Real.mul_rpow (by positivity) (hn v _),
    ← Real.rpow_mul hh.le]
  linear_combination (slope γ B (h^(-k)*val u ω (coord h (s ω) x p))
    (h^(-k)*val v ω (coord h (s ω) x p)) *
    (val u ω (coord h (s ω) x p) - val v ω (coord h (s ω) x p))) * hs

def cost (u v : Paths.Field Ω) (a γ B k h s x : ℝ) (ω : Ω) (p : Plane) :=
  heatKernel (4*h-2*(p.1-s)) (p.2-x) ^ a * |originalR u v γ B k h ω p| ^ a

theorem clock_scale (u v : Paths.Field Ω) (hh : 0 < h) (a γ B k : ℝ)
    (s : Ω → ℝ) (x : ℝ) (ω : Ω) :
    residualClock a (rem γ B (height u h k s x) (height v h k s x)) ω =
      ((Real.sqrt h)^a * (h^(-k*γ))^a * (h⁻¹*(Real.sqrt h)⁻¹)) *
        ∫ p, cost u v a γ B k h (s ω) x ω p ∂physical h (s ω) := by
  rw [mul_assoc,← coord_integral hh (s ω) x,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [slab_time_ae] with p hp
  have ht : 0 < 4-2*p.1 := by linarith [hp.2]
  have he : weight p = Real.sqrt h * heatKernel
      (4*h-2*((s ω + h*p.1)-s ω)) ((x+Real.sqrt h*p.2)-x) := by
    simpa only [weight,sub_self,zero_div,sub_zero,
      show 4*h-2*((s ω+h*p.1)-s ω) = h*(4-2*p.1) by ring] using
        heatZoomKernel hh ht x p.2 x
  rw [density,he,rem_scale _ _ hh,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hh _),
    Real.mul_rpow (Real.sqrt_nonneg h) (heatKernel_nonneg _ _),
    Real.mul_rpow (by positivity) (abs_nonneg _)]
  exact mul_mul_mul_comm _ _ _ _

theorem balanced_clock (u v : Paths.Field Ω) (hh : 0 < h) (a γ B k : ℝ)
    (bal : k*(a-a*γ) = (3-a)/2) (s : Ω → ℝ) (x : ℝ) (ω : Ω) :
    rawClock u v a γ B k h s x ω =
      h ^ (-k*a) * ∫ p, cost u v a γ B k h (s ω) x ω p ∂physical h (s ω) := by
  rw [← clock_eq,clock_scale _ _ hh]
  congr 1
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hh.le,← Real.rpow_mul hh.le,
    ← Real.rpow_add hh,← Real.rpow_neg hh.le,← Real.rpow_neg_one,
    ← Real.rpow_add hh,← Real.rpow_add hh]
  congr 1
  linarith

end Unified.Local20.Window

#check Unified.Local20.Window.clock_scale
#print axioms Unified.Local20.Window.coord_map
#print axioms Unified.Local20.Window.rem_scale
#print axioms Unified.Local20.Window.clock_scale
