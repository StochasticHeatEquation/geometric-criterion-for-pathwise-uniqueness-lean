import Unified.Local20.SinglePaste

/-! Remove the auxiliary data localization without a global second moment. -/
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
variable {γ : ℕ → Ω → WithTop ℝ≥0} {U : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {J : ℕ → ℝ≥0 → Ω → Conv.Space} {A : ℕ → Ω → Conv.Space}

def Covers (P : Measure Ω) (γ : ℕ → Ω → WithTop ℝ≥0) :=
  ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ((1:ℝ≥0) : WithTop ℝ≥0) ≤ γ n ω

theorem inside {u : WithTop ℝ≥0} (h : ((1:ℝ≥0) : WithTop ℝ≥0) ≤ u) :
    ∀ᵐ y ∂slab, Cap.Before u y := by
  filter_upwards [slab_interior] with y hy
  have ht : y.1.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr (by simpa using hy.2.le)
  exact ⟨Real.toNNReal_pos.mpr hy.1,(WithTop.coe_le_coe.mpr ht).trans h⟩

include e in
theorem pasted_agrees [Countable κ] (r : Params P F a M B R c S η δ)
    (hg : ∀ n, IsStoppingTime F (γ n)) (hc : Covers P γ)
    (ha : ∀ n, Prefix P (γ n) (base η W) (base η (A n)))
    (hu : ∀ n, Solution d D M S c (A n) (U n) (J n)) (i : ℕ) :
    EqualUntil P (γ i) (pasted U) (U i) := by
  let ρ := fun j ω => min (γ j ω) (γ i ω)
  have h (j) : Prefix P (ρ j) (base η (A j)) (base η (A i)) := by
    filter_upwards [ha j,ha i] with ω hw hv
    filter_upwards [hw,hv] with y hx hy
    intro ht
    exact (hx ⟨ht.1,ht.2.trans (min_le_left ..)⟩).symm.trans
      (hy ⟨ht.1,ht.2.trans (min_le_right ..)⟩)
  have he (j) := before_unique e r ((hg j).min (hg i)) (hu j) (hu i) (h j)
  filter_upwards [hc,ae_all_iff.mpr he] with ω hω hw
  filter_upwards [ae_all_iff.mpr hw,slab_interior] with y hy ht
  intro hi
  have hd : Tendsto (fun n => view (U n) ω y) atTop (𝓝 (view (U i) ω y)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hω] with n hn
    have h1 : y.1.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr (by simpa using ht.2.le)
    exact (hy n ⟨hi.1,le_min ((WithTop.coe_le_coe.mpr h1).trans hn) hi.2⟩).symm
  exact hd.limUnder_eq

include e in
theorem glue [Countable κ] (r : Params P F a M B R c S η δ)
    (hg : ∀ n, IsStoppingTime F (γ n)) (hc : Covers P γ)
    (ha : ∀ n, Prefix P (γ n) (base η W) (base η (A n)))
    (hu : ∀ n, Solution d D M S c (A n) (U n) (J n))
    (hf : ∀ n, energy P 0 (U n) ≠ ∞) (hp : ∀ n, Positive P (view (U n))) :
    ∃ L, Solution d D M S c W (pasted U) L ∧ Positive P (view (pasted U)) := by
  have he := pasted_agrees e r hg hc ha hu
  have hx : ∀ᵐ ω ∂P, ∃ n, view (U n) ω =ᵐ[slab] view (pasted U) ω := by
    filter_upwards [hc,ae_all_iff.mpr he] with ω hω hw
    obtain ⟨n,hn⟩ := hω.exists
    refine ⟨n,?_⟩
    filter_upwards [hw n,inside hn] with y hy ht
    exact (hy ht).symm
  have p := pasted_pred fun n => (hu n).pred
  have hm : ∀ᵐ ω ∂P, MemLp (view (pasted U) ω) 2 slab := by
    filter_upwards [hx,ae_all_iff.mpr (fun n => (hu n).mem)] with ω hω hw
    obtain ⟨n,hn⟩ := hω
    exact (hw n).ae_eq hn
  have px := raw_pred (input_pred (pred_view r.pred) p)
  have fx := clock a r.nonneg r.radius r.coeff r.support p hm
  obtain ⟨L,j⟩ := Tail.jump_exists d D px (region_meas r.meas) fx
  let Y := base η W + (image η L 1 - fee a M η (view c) (pasted U))
  have hy : Step d D M η S c W (pasted U) Y := ⟨L,j,rfl⟩
  have eq (n) := agree_map e r (hg n) (ha n) p hm hy (hu n) (hf n) (he n)
  refine ⟨L,⟨p,hm,j,?_⟩,?_⟩
  · filter_upwards [hc,ae_all_iff.mpr eq] with ω hω hw
    obtain ⟨n,hn⟩ := hω.exists
    have hz := hw n
    simp only [Y,Pi.add_apply,Pi.sub_apply,base,image,fee,← map_sub,← map_add] at hz
    filter_upwards [hz,inside hn,discount_ae η
      (W ω + (L 1 ω - Cap.potential a M (linearInput (view c) (view (pasted U)) ω)))]
      with z h1 h2 h3
    exact mul_left_cancel₀ (w_pos η z).ne' (h3.symm.trans (h1 h2))
  · filter_upwards [hx,ae_all_iff.mpr hp] with ω hω hw
    obtain ⟨n,hn⟩ := hω
    filter_upwards [hw n,hn] with y hy heq
    exact hy.trans_eq heq

end Unified.Local20.Single
