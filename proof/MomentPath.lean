import BlockRead

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

def MomentPath (P : Measure Ω) (t : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ u : ℝ≥0 → Lp ℝ 2 P, ContinuousOn u (Iic t) ∧ ∀ s ≤ t, H s =ᵐ[P] u s

variable {t : ℝ≥0} {H G : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem MomentPath.mem (h : MomentPath P t H) {s : ℝ≥0} (hs : s ≤ t) : MemLp (H s) 2 P := by
  obtain ⟨u,_,hu⟩ := h
  exact (Lp.memLp (u s)).ae_eq (hu s hs).symm

omit [IsProbabilityMeasure P] in
theorem MomentPath.mul (h : MomentPath P t H) {a : ℝ≥0 → ℝ} (ha : Continuous a) :
    MomentPath P t (fun s ω => a s * H s ω) := by
  obtain ⟨u,hc,hu⟩ := h
  refine ⟨fun s => a s • u s,ha.continuousOn.smul hc,fun s hs => ?_⟩
  filter_upwards [hu s hs,Lp.coeFn_smul (a s) (u s)] with ω hw he
  simp only [hw,he,Pi.smul_apply,smul_eq_mul]

omit [IsProbabilityMeasure P] in
theorem MomentPath.sub (h : MomentPath P t H) (g : MomentPath P t G) :
    MomentPath P t (fun s ω => H s ω - G s ω) := by
  obtain ⟨u,hc,hu⟩ := h
  obtain ⟨v,hd,hv⟩ := g
  refine ⟨fun s => u s - v s,hc.sub hd,fun s hs => ?_⟩
  filter_upwards [hu s hs,hv s hs,Lp.coeFn_sub (u s) (v s)] with ω hw hh he
  simp only [hw,hh,he,Pi.sub_apply]

omit [IsProbabilityMeasure P] in
theorem MomentPath.lip (h : MomentPath P t H) {b : ℝ → ℝ} {K : ℝ≥0}
    (hb : LipschitzWith K b) (hz : b 0 = 0) :
    MomentPath P t (fun s ω => b (H s ω)) := by
  obtain ⟨u,hc,hu⟩ := h
  refine ⟨fun s => hb.compLp hz (u s),(hb.continuous_compLp hz).comp_continuousOn hc,
    fun s hs => ?_⟩
  filter_upwards [hu s hs,hb.coeFn_compLp hz (u s)] with ω hw he
  simp only [hw,he,Function.comp_apply]

omit [IsProbabilityMeasure P] in
theorem MomentPath.shorter (h : MomentPath P t H) {r : ℝ≥0} (hr : r ≤ t) :
    MomentPath P r H := by
  obtain ⟨u,hc,hu⟩ := h
  exact ⟨u,hc.mono (Iic_subset_Iic.mpr hr),fun s hs => hu s (hs.trans hr)⟩

omit [IsProbabilityMeasure P] in
theorem sq_distance {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : Lp ℝ 2 μ} {a b : α → ℝ} (ha : a =ᵐ[μ] u) (hb : b =ᵐ[μ] v) :
    (∫ ω, (a ω - b ω)^2 ∂μ) = ‖u - v‖^2 := by
  rw [lp_square]
  apply integral_congr_ae
  filter_upwards [ha,hb,Lp.coeFn_sub u v] with ω h h' e
  simp only [h,h',e,Pi.sub_apply]

omit [IsProbabilityMeasure P] in
theorem MomentPath.limit (h : MomentPath P t H) {s : ℝ≥0} (hs : s ≤ t)
    {r : ℕ → ℝ≥0} (hr : ∀ k, r k ≤ t) (hl : Tendsto r atTop (𝓝 s)) :
    Tendsto (fun k => ∫ ω, (H (r k) ω - H s ω)^2 ∂P) atTop (𝓝 0) := by
  obtain ⟨u,hc,hu⟩ := h
  have hh := (hc s hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall hr⟩)
  simp only [fun k => sq_distance (hu (r k) (hr k)) (hu s hs)]
  simpa only [Function.comp_def,sub_self,norm_zero,zero_pow (by norm_num : 2 ≠ 0)] using
    ((hh.sub_const (u s)).norm.pow 2)

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.MomentPath.mem
#print axioms Unified.Theory12.DC30.MomentPath.mem
#check Unified.Theory12.DC30.MomentPath.mul
#print axioms Unified.Theory12.DC30.MomentPath.mul
#check Unified.Theory12.DC30.MomentPath.lip
#print axioms Unified.Theory12.DC30.MomentPath.lip
#check Unified.Theory12.DC30.MomentPath.sub
#print axioms Unified.Theory12.DC30.MomentPath.sub
#check Unified.Theory12.DC30.MomentPath.limit
#print axioms Unified.Theory12.DC30.MomentPath.limit
