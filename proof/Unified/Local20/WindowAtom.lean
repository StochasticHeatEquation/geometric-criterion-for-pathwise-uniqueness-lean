import Unified.Local20.WindowOperator

/-! Rescaling of convolution atoms and of the power input. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
open scoped Unified.Conv
variable {h : ℝ≥0} (hh : 0 < h) (k x : ℝ)

theorem atom_scale (t : ℝ≥0) (y : ℝ) :
    dilation hh k x (Conv.atom h t y) = ((h:ℝ)^(-k) / Real.sqrt h) •
      atom ((t:ℝ)/h,(y-x)/Real.sqrt h) := by
  let z := (y-x)/Real.sqrt h
  have hp : (0:ℝ) < h := hh
  rw [← NNReal.coe_div,← restrictHeat_atom]
  apply Lp.ext
  filter_upwards [dilation_ae hh k x (Conv.atom h t y),
    coord_ae hh x (Conv.atom_ae h t y),Lp.coeFn_smul ((h:ℝ)^(-k) / Real.sqrt h)
      (restrictHeat (Conv.atom 1 (t/h) z)),restrictHeat_ae (Conv.atom 1 (t/h) z),
    ae_mono slab_le (Conv.atom_ae 1 (t/h) z),slab_interior] with p ha hb hc hd he ht
  rw [ha,hc,Pi.smul_apply,hd]
  change weight p * ((h:ℝ)^(-k) * (Conv.atom h t y) (coord h 0 x p)) =
    ((h:ℝ)^(-k) / Real.sqrt h) * (weight p * (Conv.atom 1 (t/h) z) p)
  rw [hb,he]
  have hu : (h:ℝ)*p.1 < h := mul_lt_of_lt_one_right hp ht.2
  simp only [coord,Prod.map,zero_add,NNReal.coe_div,NNReal.coe_one,
    hu,ht.2,and_true,div_lt_iff₀ hp,mul_comm p.1 (h:ℝ)]
  split_ifs with hs
  · have hr : 0 < p.1 - (t:ℝ)/h := sub_pos.mpr ((div_lt_iff₀ hp).mpr (by rwa [mul_comm]))
    rw [show z-p.2 = -(p.2-(y-x)/Real.sqrt h) by unfold z; ring,heatKernel_neg,
      heatZoomKernel hp hr,show (h:ℝ)*(p.1-(t:ℝ)/h) = h*p.1-t by field_simp,
      show y-(x+Real.sqrt h*p.2) = -(x+Real.sqrt h*p.2-y) by ring,heatKernel_neg]
    field_simp
  · simp

variable {a : Stable.Index} {γ : ℝ}

include hh in
theorem balance (bal : k*(a.val-a.val*γ) = (3-a.val)/2) :
    (h:ℝ)^(-k) / Real.sqrt h * markUnit a h = (h:ℝ)^(-k*γ) := by
  have hp : (0:ℝ) < h := hh
  have ha := zero_lt_one.trans a.property.1
  rw [markUnit,Real.sqrt_eq_rpow,← Real.rpow_sub hp,← Real.rpow_add hp]
  congr 1
  field_simp
  linarith

variable {Ω : Type*} {τ : Ω → ℝ≥0} {u v : Paths.Field Ω}

include hh in
theorem zoom_at (u : Paths.Field Ω) (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    zoom u h k τ x ω ((t:ℝ)/h,(y-x)/Real.sqrt h) =
      (h:ℝ)^(-k) * (Shift.density τ u t ω y : ℝ) := by
  have hp : (0:ℝ) < h := hh
  rw [← NNReal.coe_div]
  change readField (zoom u h k τ x) (t/h) ω _ = _
  rw [zoom_read,mul_div_cancel₀ _ hh.ne',mul_div_cancel₀ _ (Real.sqrt_pos.mpr hp).ne',
    add_sub_cancel]

theorem driver_scale (bal : k*(a.val-a.val*γ) = (3-a.val)/2) (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    driver (powerDiff γ (zoom u h k τ x) (zoom v h k τ x)) (t/h) ω ((y-x)/Real.sqrt h) =
      markUnit a h • dilation hh k x
        (Conv.integrand h γ (Shift.density τ u) t ω y - Conv.integrand h γ (Shift.density τ v) t ω y) := by
  have hp : (0:ℝ) < h := hh
  simp only [driver,emission,powerDiff,NNReal.coe_div,zoom_at hh k x,
    Conv.integrand,← sub_smul,map_smul,atom_scale,smul_smul]
  congr 1
  rw [Real.mul_rpow (by positivity) (NNReal.coe_nonneg _),
    Real.mul_rpow (by positivity) (NNReal.coe_nonneg _),← Real.rpow_mul hp.le,
    ← balance hh k bal]
  ring

end Unified.Local20.Window

#check Unified.Local20.Window.driver_scale
#print axioms Unified.Local20.Window.atom_scale
#print axioms Unified.Local20.Window.driver_scale
