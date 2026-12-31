import Unified.Theory07.WindowComposition
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Function
noncomputable section
namespace Unified.Theory07.Killing
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} {a : ℝ}

variable {D : Set ℝ≥0} {ε : ℝ}

/-- Continuity-free version on an arbitrary countable set of times. -/
theorem countable_max (h : IsPreBrownianReal W P) (hD : D.Countable)
    (hs : D ⊆ Iic T) (hT : 0 < T) (ha : 0 ≤ a) :
    P.real (over W D a) ≤ 2*exp (-(a^2)/(2*T)) := by
  classical
  have : Countable D := hD.to_subtype
  let A (f : Finset D) := ⋃ t ∈ f.image Subtype.val, crossing W a t
  have hm : Monotone A := by
    intro s f hsf ω hw
    obtain ⟨t,ht,he⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨t,Finset.image_mono Subtype.val hsf ht,he⟩
  have he : over W D a = ⋃ f, A f := by
    ext ω
    constructor
    · rintro ⟨t,ht,hw⟩
      exact mem_iUnion.mpr ⟨{⟨t,ht⟩},mem_iUnion₂.mpr ⟨t,by simp,hw⟩⟩
    · intro hw
      obtain ⟨f,hf⟩ := mem_iUnion.mp hw
      obtain ⟨t,ht,hew⟩ := mem_iUnion₂.mp hf
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨_,z.property,hew⟩
  rw [he,measureReal_def]
  refine le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top P _)).comp
    (tendsto_measure_iUnion_atTop hm)) ?_
  intro f
  apply finite_max h hT ha (f.image Subtype.val)
  intro t ht
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ht
  exact hs z.property

def osc (W : ℝ≥0 → Ω → ℝ) (D : Set ℝ≥0) (a : ℝ) (b T : ℝ≥0) :=
  {ω | ∃ t ∈ D, b ≤ t ∧ t ≤ b+T ∧ a < |W t ω - W b ω|}

theorem osc_bound (h : IsPreBrownianReal W P) (hD : D.Countable)
    (hT : 0 < T) (ha : 0 ≤ a) (b : ℝ≥0) :
    P.real (osc W D a b T) ≤ 4*exp (-(a^2)/(2*T)) := by
  let E := ((fun t => t-b) '' D) ∩ Iic T
  have hc : E.Countable := (hD.image _).mono inter_subset_left
  let Y := fun u ω => W (b+u) ω - W b ω
  have hy : IsPreBrownianReal Y P := h.shift b
  have he : osc W D a b T ⊆ over Y E a ∪ over (-Y) E a := by
    rintro ω ⟨t,ht,hl,hu,hx⟩
    have hm : t-b ∈ E := ⟨⟨t,ht,rfl⟩,mem_Iic.mpr (tsub_le_iff_right.mpr (by rwa [add_comm]))⟩
    have eq : Y (t-b) ω = W t ω - W b ω := by simp [Y,add_tsub_cancel_of_le hl]
    rw [← eq] at hx
    exact (lt_abs.mp hx).imp (fun e => ⟨t-b,hm,e⟩) (fun e => ⟨t-b,hm,by simpa using e⟩)
  refine ((measureReal_mono he).trans (measureReal_union_le _ _)).trans ?_
  linarith [countable_max hy hc inter_subset_right hT ha,
    countable_max hy.neg hc inter_subset_right hT ha]

def meshBad (W : ℝ≥0 → Ω → ℝ) (D : Set ℝ≥0) (a : ℝ) (M n : ℕ) :=
  ⋃ k ∈ Finset.range (M*n), osc W D a (k/n : ℝ≥0) (2/n)

theorem mesh_bound (h : IsPreBrownianReal W P) (hD : D.Countable)
    (ha : 0 ≤ a) (M n : ℕ) (hn : 0 < n) :
    P.real (meshBad W D a M n) ≤ (4*M : ℝ) * (n * exp (-(a^2/4)*n)) := by
  have hn' : (0:ℝ) < n := by positivity
  have he : -(a^2)/(2*((2/n : ℝ≥0) : ℝ)) = -(a^2/4)*n := by
    push_cast
    field_simp
    norm_num
  unfold meshBad
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum (s := Finset.range (M*n)) fun k _ =>
    osc_bound h hD (show (0:ℝ≥0) < 2/n by positivity) ha (k/n)).trans_eq ?_
  rw [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_mul]
  ring

theorem good_mesh_ae (h : IsPreBrownianReal W P) (hD : D.Countable)
    (ha : 0 < a) (M : ℕ) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, 0 < n ∧ ω ∉ meshBad W D a M n := by
  have ht := ((Real.summable_pow_mul_exp_neg_nat_mul 1 (show 0 < a^2/4 by positivity)).tendsto_atTop_zero).const_mul (4*M : ℝ)
  simp only [pow_one,mul_zero] at ht
  rw [ae_iff,← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  refine (measureReal_mono (μ := P) ?_).trans (mesh_bound h hD ha.le M n hn)
  exact fun ω hw => Classical.byContradiction fun hbad => hw ⟨n,hn,hbad⟩

#print axioms countable_max
#print axioms osc_bound
#print axioms mesh_bound
#print axioms good_mesh_ae
end Unified.Theory07.Killing
