import DF5R4Rectangle
import DF5R4Affinity
import L16R5.DF5R4Affine

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace SheTheorem Unified
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group11.Fibre.DF5
open Unified.Local16.Strong
open G23.JointLaw (path path_meas path_agrees)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1600000
local instance : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩
local instance : PolishSpace (FiniteMeasure ℝ) := Stamp.state_polish
open CriticalGeometry CriticalGeometry.DF5

universe w
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {μ ν : FiniteMeasure ℝ} {α : ℝ} {u v : Paths.Field Ω} {X Y : Paths.Process Ω}
    {Φ : FiniteMeasure ℝ → ℝ} {h l : ℝ}


def fieldBand (γ k h : ℝ) (p : Plane₂ × (ℝ × ℝ)) : ℝ :=
  min 1 (|h^(-k) * p.2.1 - h^(-k) * p.2.2|^γ)

theorem fieldBand_meas (γ k h : ℝ) : Measurable (fieldBand γ k h) := by
  unfold fieldBand
  fun_prop

theorem fieldBand_bound (γ k h : ℝ) (p : Plane₂ × (ℝ × ℝ)) :
    fieldBand γ k h p ∈ Icc (0:ℝ) 1 := by
  unfold fieldBand
  rw [mem_Icc]
  exact ⟨le_min zero_le_one (Real.rpow_nonneg (abs_nonneg _) _),min_le_left _ _⟩

abbrev bandM (h x : ℝ) (n : ℕ) :=
  rectM (400*h+h*0) (400*h+h*1) (x+Real.sqrt h * (-(n:ℝ))) (x+Real.sqrt h * n)

theorem bandM_le (hh : 0 < h) (x : ℝ) (n : ℕ) : bandM h x n ≤ futurePlane :=
  rectangle_le (fun _ hi => lt_of_lt_of_le (by positivity) hi.1)

omit [F.IsRightContinuous] in
theorem rect_band (pu : Paths.PredictableField F.predictable u) (pv : Paths.PredictableField F.predictable v)
    (s : ℝ≥0) (hh : 0 < h) (γ k x : ℝ) (n : ℕ) :
    band (Shift.density (fun _ => s) u) (Shift.density (fun _ => s) v) γ k h (400*h) x n =
      (h⁻¹ * (Real.sqrt h)⁻¹) • fieldOcc s (bandM h x n) (fieldBand γ k h) u v := by
  funext ω
  let f := fun p : Plane₂ => fieldBand γ k h
    (p,(u (s+p.1.toNNReal) ω p.2 : ℝ),(v (s+p.1.toNNReal) ω p.2 : ℝ))
  have m (w : Paths.Field Ω) (pw : Paths.PredictableField F.predictable w) :
      Measurable (fun p : Plane₂ => (w (s+p.1.toNNReal) ω p.2 : ℝ)) := by
    have hm : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => w z.1.1 z.1.2 z.2) :=
      Measurable.mono pw (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
    have me : Measurable (fun p : Plane₂ => ((s+p.1.toNNReal,ω),p.2)) := by fun_prop
    exact NNReal.continuous_coe.measurable.comp (hm.comp me)
  have hf : reg4 f :=
    ⟨(fieldBand_meas γ k h).comp (measurable_id.prodMk ((m u pu).prodMk (m v pv))),
      fun _ => fieldBand_bound _ _ _ _⟩
  rw [band,bandIntegral,slab_rect]
  exact affine_rect hf zero_le_one (neg_le_self (Nat.cast_nonneg n)) hh
    (Real.sqrt_pos.mpr hh) (400*h) x


theorem rational_band (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α ν Y v)
    (hh : 0 < h) (hl : 400*h < l) (γ k x : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 mS} [G.IsComplete Q] [G.IsRightContinuous]
      {X' Y' : Paths.Process S} {u' v' : Paths.Field S},
      Paths.PathData Q G α (X (baseTime l h) ω) X' u' →
      Paths.PathData Q G α (Y (baseTime l h) ω) Y' v' →
      (∀ q : ℚ, 0 < q → Q.map (stateAt X' Y' (qtime q)) =
        lawAfter P F (baseTime l h) X Y (qtime q) ω) →
      compactMoment P F u v γ k h l x n ω =
        ∫ z, band u' v' γ k h (400*h) x n z ∂Q := by
  let t := baseTime l h
  let c := h⁻¹ * (Real.sqrt h)⁻¹
  have e : band u v γ k h l x n = c • fieldOcc t (bandM h x n) (fieldBand γ k h) u v :=
    (band_shift u v hh hl γ k x n).symm.trans (rect_band px.predictable py.predictable t hh γ k x n)
  have a := rational_field_occ px py t (bandM_le hh x n) (fieldBand_meas γ k h)
    (C:=1) (fun p => (Real.norm_of_nonneg (fieldBand_bound γ k h p).1).trans_le
      (fieldBand_bound γ k h p).2)
  have eq := condExp_smul (μ:=P) c (fieldOcc t (bandM h x n) (fieldBand γ k h) u v) (F t)
  filter_upwards [a,eq] with ω ra he
  intro S mS Q iQ G cg rg X' Y' u' v' px' py' rat
  have b := ra px' py' rat
  have d := rect_band px'.predictable py'.predictable 0 hh γ k x n
  have e₁ (w : Paths.Field S) : Shift.density (fun _ => 0) w = w := by
    funext s z y
    simp only [Shift.density,zero_add]
  rw [e₁,e₁] at d
  change P[band u v γ k h l x n | F t] ω = _
  rw [e,he,Pi.smul_apply,b,d,← integral_smul]
  rfl

end SHEUnified.Group11.Fibre.DF5

#check @SHEUnified.Group11.Fibre.DF5.fieldBand_meas
#print axioms SHEUnified.Group11.Fibre.DF5.fieldBand_meas
#check @SHEUnified.Group11.Fibre.DF5.fieldBand_bound
#print axioms SHEUnified.Group11.Fibre.DF5.fieldBand_bound
#check @SHEUnified.Group11.Fibre.DF5.bandM_le
#print axioms SHEUnified.Group11.Fibre.DF5.bandM_le
#check @SHEUnified.Group11.Fibre.DF5.rect_band
#print axioms SHEUnified.Group11.Fibre.DF5.rect_band
#check @SHEUnified.Group11.Fibre.DF5.rational_band
#print axioms SHEUnified.Group11.Fibre.DF5.rational_band
