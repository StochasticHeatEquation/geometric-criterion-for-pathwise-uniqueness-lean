import Unified.Theory15.MildAfterCutSpace

/- An E r T valued integrand on the original physical space. The
   existing clock estimates restrict to (r,T] by monotonicity. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction Unified.Conv
namespace Unified.Theory15.AfterCut
open Local16.ClockRoot

variable {r T v : ℝ≥0}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X : Paths.Process Ω} {u b : Paths.Field Ω} {μ : FiniteMeasure ℝ} {a γ : ℝ}

def H (r T : ℝ≥0) (b : Paths.Field Ω) (v : ℝ≥0) (ω : Ω) (z : ℝ) : E r T :=
  (b v ω z : ℝ) • atom r T v z

omit m in
theorem H_ae (r T : ℝ≥0) (b : Paths.Field Ω) (v : ℝ≥0) (ω : Ω) (z : ℝ) :
    H r T b v ω z =ᵐ[slab r T] fun p => bracket T v z p * (b v ω z : ℝ) := by
  filter_upwards [Lp.coeFn_smul (b v ω z : ℝ) (atom r T v z),atom_ae r T v z] with p hp he
  rw [H,hp,Pi.smul_apply,he,smul_eq_mul,mul_comm]

omit m in
theorem H_eq (r T : ℝ≥0) (b : Paths.Field Ω) (v : ℝ≥0) (ω : Ω) (z : ℝ) :
    H r T b v ω z = project r T (Conv.integrand T 1 b v ω z) := by
  rw [Conv.integrand,Real.rpow_one,project_smul]
  rfl

theorem pred (hb : Paths.PredictableField F.predictable b) (r T : ℝ≥0) :
    Tail.Pred F (H r T b) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have he : H r T b = fun s ω z => project r T (Conv.integrand T 1 b s ω z) :=
    funext fun s => funext fun ω => funext (H_eq r T b s ω)
  rw [he]
  exact (project_cont r T).measurable.comp (Conv.integrand_pred hb T 1)

theorem clock (ha : 0 < a) (r : ℝ≥0)
    (hf : ∀ᵐ ω ∂P, Tail.clock a 0 T (Conv.integrand T 1 b) ω ≠ ∞) :
    ∀ᵐ ω ∂P, Tail.clock a r T (H r T b) ω ≠ ∞ := by
  have he (s : ℝ≥0) (ω : Ω) (z : ℝ) :
      ‖H r T b s ω z‖ ≤ ‖Conv.integrand T 1 b s ω z‖ := by
    rw [H_eq]
    exact project_le r T _
  filter_upwards [hf] with ω hw
  refine ne_top_of_le_ne_top hw ((Tail.clock_mono ha.le he r T ω).trans ?_)
  exact lintegral_mono_set (Ioc_subset_Ioc_left (NNReal.coe_le_coe.mpr (show 0 ≤ r from bot_le)))

omit m in
theorem scalar (G : Mild.Source) (r T : ℝ≥0) (b : Paths.Field Ω) :
    (fun s ω y => inner ℝ (observe r T G) (Tail.window r T (H r T b) s ω y)) =
      Gaussian.integrand 1 b (after r (G.potential T)) := by
  funext s ω y
  by_cases hs : r < s
  · have hz : 0 < s := (show 0 ≤ r from bot_le).trans_lt hs
    by_cases ht : s ≤ T
    · simp only [Tail.window,ite_eq_left (show s ∈ Ioc r T from ⟨hs,ht⟩),H,
        real_inner_smul_right,atom_pair G hs.le,Conv.atom_pair G T s y hz,Gaussian.integrand,
        after,indicator_of_mem (show (s,y) ∈ Prod.fst ⁻¹' Ioi r from hs),Real.rpow_one]
      exact mul_comm _ _
    · simp [Tail.window,ht,Gaussian.integrand,after,hs,Conv.potential_off G
        (show s ∉ Ioc 0 T from fun h => ht h.2)]
  · simp [Tail.window,hs,Gaussian.integrand,after]

open Stable in
omit m in
theorem scalar_marked (G : Mild.Source) (r T : ℝ≥0) (b : Paths.Field Ω) :
    markedSlice (fun ω s y => inner ℝ (observe r T G) (H r T b s ω y)) r T univ =
      timeMarkField 1 b (after r (G.potential T)) := by
  funext z
  rcases z with ⟨ω,v,y,q⟩
  have he := congrFun (congrFun (congrFun (scalar G r T b) v) ω) y
  dsimp only [Tail.window,Gaussian.integrand] at he
  by_cases hv : v ∈ Ioc r T
  · rw [ite_eq_left hv] at he
    simp only [markedSlice,indicator_of_mem
      (show (v,y,q) ∈ (univ : Set Point) ∩ Prod.fst ⁻¹' Ioc r T from ⟨trivial,hv⟩),
      he,timeMarkField]
  · rw [ite_eq_right hv,inner_zero_right] at he
    simp only [markedSlice,indicator_of_notMem
      (show (v,y,q) ∉ (univ : Set Point) ∩ Prod.fst ⁻¹' Ioc r T from fun h => hv h.2),
      timeMarkField,← he,zero_mul]

open Classical in
def indices (r T : ℝ≥0) := (Tail.basis_exists (E r T)).choose
instance : Countable (indices r T) := (Tail.basis_exists (E r T)).choose_spec.1.to_subtype
def basis (r T : ℝ≥0) : HilbertBasis (indices r T) ℝ (E r T) :=
  (Tail.basis_exists (E r T)).choose_spec.2.some

end Unified.Theory15.AfterCut
