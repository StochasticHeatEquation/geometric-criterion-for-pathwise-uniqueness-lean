import Unified.Local17.WhiteEquation
import Unified.RebaseWhiteGrid

/-! A deterministic zoom of an original elementary predictable grid.
The random coefficients stay measurable at the transformed left endpoints. -/
open MeasureTheory ProbabilityTheory SheTheorem Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Zoom

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}


def cell (hT : 0 < T) (x : ℝ) (D : SpatialCell) : SpatialCell where
  carrier := (fun y : ℝ => y*Real.sqrt T+x) ⁻¹' D.carrier
  measurable := (by fun_prop : Measurable (fun y : ℝ => y*Real.sqrt T+x)) D.measurable
  finiteVolume := by
    rw [← Measure.map_apply (by fun_prop) D.measurable,
      Rescale.reverseVolume (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)) x,smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top D.finiteVolume

theorem rectangle (hT : 0 < T) (x : ℝ) (D : SpatialCell) (s t : ℝ≥0) :
    window hT x ((cell hT x D).rectangle (s/T) (t/T)) = D.rectangle s t := by
  have ht := NNReal.coe_pos.mpr hT
  have hs := Real.sqrt_pos.mpr ht
  suffices e : (window hT x ((cell hT x D).rectangle (s/T) (t/T))).carrier =
      (D.rectangle s t).carrier by
    generalize window hT x _ = A at e ⊢
    generalize D.rectangle s t = B at e ⊢
    cases A; cases B; congr
  ext p
  simp [window,coords,SpatialCell.rectangle,cell,mem_Ioc,div_lt_div_iff_of_pos_right ht,
    div_le_div_iff_of_pos_right ht,div_mul_cancel₀ _ hs.ne']

def grid (hT : 0 < T) (x c : ℝ) (a : GridRep P F) : GridRep P (changed F hT) where
  count := a.count
  grid := {
    left := fun i => a.grid.left i / T
    right := fun i => a.grid.right i / T
    ordered := fun i => div_le_div_of_nonneg_right (a.grid.ordered i) hT.le
    separated := fun i j hij => div_le_div_of_nonneg_right (a.grid.separated i j hij) hT.le }
  data i := {
    count := (a.data i).count
    cell := fun j => cell hT x ((a.data i).cell j)
    coeff := fun j w => c * (a.data i).coeff j w
    measurable := by
      intro j
      change Measurable[F (T*(a.grid.left i/T))] _
      rw [mul_div_cancel₀ _ hT.ne']
      exact measurable_const.mul ((a.data i).measurable j)
    squareIntegrable := fun j => ((a.data i).squareIntegrable j).const_mul c }

def spaceTime (T : ℝ≥0) (x : ℝ) : ℝ × Ω × ℝ → ℝ × Ω × ℝ :=
  Prod.map (fun s : ℝ => (T:ℝ)*s) (Prod.map id (fun y : ℝ => y*Real.sqrt T+x))

theorem grid_field (hT : 0 < T) (x c : ℝ) (a : GridRep P F) :
    (grid hT x c a).grid.productField (grid hT x c a).data =
      c • (a.grid.productField a.data ∘ spaceTime T x) := by
  funext p
  rcases p with ⟨s,w,y⟩
  have ht := NNReal.coe_pos.mpr hT
  simp only [grid,ElementaryGrid.productField,ElementaryGrid.field,spaceTime,
    Prod.map_apply,id_eq,Pi.smul_apply,smul_eq_mul,Function.comp_apply,Finset.mul_sum,
    NNReal.coe_div,indicator,mem_Ioc,div_lt_iff₀' ht,le_div_iff₀' ht]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · simp only [ElementarySlab.spatial,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [cell,indicator,mul_ite,mul_zero]
    split_ifs <;> rfl
  · simp

variable [IsProbabilityMeasure P]

theorem grid_value (W : WhiteNoise P F) (hT : 0 < T) (x c : ℝ) (a : GridRep P F) :
    (grid hT x c a).value (noise W hT x) = (factor T * c) • a.value W := by
  apply Lp.ext
  refine ((grid hT x c a).grid.memLp_integral _ (noise W hT x)).coeFn_toLp.trans ?_
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul _ (a.value W)).symm
  filter_upwards [(a.grid.memLp_integral a.data W).coeFn_toLp] with w hw
  change _ = (factor T * c) * ((a.grid.memLp_integral a.data W).toLp _ : Ω → ℝ) w
  rw [hw]
  simp only [grid,ElementaryGrid.integral,ElementarySlab.integral,blockIntegral,noise,
    rectangle,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Unified.Local17.Zoom

#check Unified.Local17.Zoom.cell
#print axioms Unified.Local17.Zoom.cell
#check Unified.Local17.Zoom.rectangle
#print axioms Unified.Local17.Zoom.rectangle
#check Unified.Local17.Zoom.grid
#print axioms Unified.Local17.Zoom.grid
#check Unified.Local17.Zoom.spaceTime
#print axioms Unified.Local17.Zoom.spaceTime
#check Unified.Local17.Zoom.grid_field
#print axioms Unified.Local17.Zoom.grid_field
#check Unified.Local17.Zoom.grid_value
#print axioms Unified.Local17.Zoom.grid_value
