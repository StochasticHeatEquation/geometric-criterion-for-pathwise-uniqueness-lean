import Unified.Local20.SingleBefore
import Unified.Local20.SingleDifference

/-! Causality of the density and potential and comparison of two
solutions with inputs equal up to a common stopping time. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Single
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

open Cap (view)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {S : Set ℝ} {M : ℝ}

variable {η : ℝ≥0} {B R δ : ℝ} {b : Ω → Field} {H V : ℝ≥0 → Ω → ℝ → ℝ}
    {κ : Type*} {d : HilbertBasis κ ℝ Conv.Space}
    {L N : ℝ≥0 → Ω → Conv.Space}
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ Hilbert)

variable {c : ℝ≥0 → Ω → ℝ → ℝ} {W : Ω → Conv.Space}
open Past (test cutoff center obs obs_limit)
variable {τ : Ω → WithTop ℝ≥0} {X Y : Ω → Hilbert}

theorem mix_test (η : ℝ≥0) (n : ℕ) (v : Plane) {f : Field} (h : Integrable f slab) :
    ⟪test n v,discount η (mix slab id f)⟫_ℝ =
    ∫ y, f y * ⟪test n v,discount η (heatAtom y)⟫_ℝ ∂slab := by
  have hi := mix_int measurable_id h
  rw [mix,← (discount η).integral_comp_comm hi,
    ← integral_inner ((discount η).integrable_comp hi)]
  simp only [id_eq,map_smul,real_inner_smul_right]

theorem mix_before (η : ℝ≥0) (n : ℕ) (v : Plane) {f g : Field}
    (hf : Integrable f slab) (hg : Integrable g slab) {u : WithTop ℝ≥0}
    (h : ∀ᵐ y ∂slab, Cap.Before u y → f y = g y) (ht : (cutoff n v : WithTop ℝ≥0) ≤ u) :
    ⟪test n v,discount η (mix slab id f)⟫_ℝ =
    ⟪test n v,discount η (mix slab id g)⟫_ℝ := by
  rw [mix_test η n v hf,mix_test η n v hg]
  apply integral_congr_ae
  filter_upwards [h,slab_interior] with y hy hs
  by_cases hc : y.1.toNNReal ≤ cutoff n v
  · rw [hy ⟨Real.toNNReal_pos.mpr hs.1,(WithTop.coe_le_coe.mpr hc).trans ht⟩]
  · have he : ⟪test n v,discount η (heatAtom y)⟫_ℝ = 0 :=
      late η n v (lt_of_not_ge hc) y.2
    rw [he,mul_zero,mul_zero]

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem data_prefix (η : ℝ≥0) {ξ ζ : Ω → FiniteMeasure ℝ} {q g : Ω → Field}
    (hq : Cap.Density P F q) (hg : Cap.Density P F g)
    (hi : ∀ᵐ ω ∂P, 0 < τ ω → ξ ω = ζ ω)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ y ∂slab, Cap.Before (τ ω) y → q ω y = g ω y) :
    Prefix P τ (base η (Cap.data ξ q)) (base η (Cap.data ζ g)) := by
  apply prefix_of_tests
  intro n v
  filter_upwards [hi,hs,hq.mass,hg.mass] with ω h k u w
  intro hp ht
  simp only [base,Cap.data,map_add,inner_add_right,h hp,mix_before η n v u w k ht]

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem fee_prefix (η : ℝ≥0) (a : Index) (M : ℝ)
    (hf : ∀ᵐ ω ∂P, Integrable (linearInput b (view H) ω) slab)
    (hg : ∀ᵐ ω ∂P, Integrable (linearInput b (view (stopField τ H)) ω) slab) :
    Prefix P τ (fee a M η b H) (fee a M η b (stopField τ H)) := by
  apply prefix_of_tests
  intro n v
  filter_upwards [hf,hg] with ω h k
  intro _ ht
  have he : ∀ᵐ y ∂slab, Cap.Before (τ ω) y →
      linearInput b (view H) ω y = linearInput b (view (stopField τ H)) ω y := by
    filter_upwards with y
    intro hy
    simp only [linearInput,Pi.mul_apply,view,Couple.Lip.slice,stopField,
      ite_eq_left (show 0 < y.1.toNNReal ∧ (y.1.toNNReal : WithTop ℝ≥0) ≤ τ ω from hy)]
  simp only [fee,Cap.potential,map_smul,real_inner_smul_right,mix_before η n v h k he ht]

variable {W' : Ω → Conv.Space}

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem prefix_add {A B C K : Ω → Hilbert} (u : Prefix P τ X Y)
    (v : Prefix P τ A B) (w : Prefix P τ C K) :
    Prefix P τ (X + (A-C)) (Y + (B-K)) := by
  filter_upwards [u,v,w] with ω hx ha hc
  simp only [Pi.add_apply,Pi.sub_apply]
  filter_upwards [hx,ha,hc,Lp.coeFn_add (X ω) (A ω-C ω),Lp.coeFn_add (Y ω) (B ω-K ω),
    Lp.coeFn_sub (A ω) (C ω),Lp.coeFn_sub (B ω) (K ω)] with z ux ua uc h1 h2 h3 h4
  intro hz
  simp only [h1,h2,Pi.add_apply,h3,h4,Pi.sub_apply,ux hz,ua hz,uc hz]

theorem prefix_map [Countable κ] (r : Params P F a M B R c S η δ)
    (hτ : IsStoppingTime F τ) (pH : PredictableField F H)
    (mH : ∀ᵐ ω ∂P, MemLp (view H ω) 2 slab) (h : Step d D M η S c W H X)
    (hf : ∀ᵐ ω ∂P, MemLp (view (stopField τ H) ω) 2 slab)
    (hw : Prefix P τ (base η W) (base η W')) :
    ∃ Y, Prefix P τ X Y ∧ Step d D M η S c W' (stopField τ H) Y := by
  obtain ⟨L,jL,rfl⟩ := h
  have p := pH.stopField hτ
  have px := raw_pred (input_pred (pred_view r.pred) pH)
  have py := raw_pred (input_pred (pred_view r.pred) p)
  have fx := clock a r.nonneg r.radius r.coeff r.support pH mH
  have fy := clock a r.nonneg r.radius r.coeff r.support p hf
  obtain ⟨J,j⟩ := Tail.jump_exists d D py (region_meas r.meas) fy
  have hu := image_prefix (η := η) (b := view c) (H := H) (L := L) (N := J) hτ
    (scalar_discount η px r.meas fx jL) (scalar_discount η py r.meas fy j)
  have hv := fee_prefix η a M (τ := τ) (H := H)
    (integrable_input r.coeff r.support mH) (integrable_input r.coeff r.support hf)
  exact ⟨_,prefix_add hw hu hv,⟨J,j,rfl⟩⟩

theorem prefix_step [Countable κ] (r : Params P F a M B R c S η δ)
    (hτ : IsStoppingTime F τ) (h : Solution d D M S c W H L)
    (hf : ∀ᵐ ω ∂P, MemLp (view (stopField τ H) ω) 2 slab)
    (hw : Prefix P τ (base η W) (base η W')) :
    ∃ X Y, Represents P η X H ∧ Prefix P τ X Y ∧ Step d D M η S c W' (stopField τ H) Y := by
  obtain ⟨X,j,hx⟩ := represented η h
  obtain ⟨Y,hp,k⟩ := prefix_map r hτ h.pred h.mem j hf hw
  exact ⟨X,Y,hx,hp,k⟩

end Unified.Local20.Single
