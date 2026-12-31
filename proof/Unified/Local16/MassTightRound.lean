import Unified.Local16.MassTightEvent

open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
variable {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω}
    {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {q B C K : ℝ} {τ : Ω → ℝ≥0}

theorem round_upper (bound : ∀ w, τ w ≤ 2) (n : ℕ) (w : Ω) :
    Unified.Shift.up τ n w ≤ 2 := by
  unfold Unified.Shift.up
  change (⌈τ w * (n+1)⌉₊ : ℝ≥0) / (n+1) ≤ 2
  apply (div_le_iff₀ (by positivity)).mpr
  have h : τ w * ((n:ℝ≥0)+1) ≤ ((2*(n+1):ℕ):ℝ≥0) := by
    push_cast
    exact mul_le_mul_of_nonneg_right (bound w) (by positivity)
  exact_mod_cast Nat.ceil_le.mpr h

theorem round_right {f : ℝ≥0 → ℝ} (hc : IsCadlag f) (w : Ω) :
    Tendsto (fun n => f (Unified.Shift.up τ n w)) atTop (𝓝 (f (τ w))) := by
  have h : Tendsto (fun n => Unified.Shift.up τ n w) atTop (𝓝[Ici (τ w)] (τ w)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Unified.Shift.up_limit τ w,
      Eventually.of_forall (Unified.Shift.up_lo τ · w)⟩
  have e : insert (τ w) (Ioi (τ w)) = Ici (τ w) := by ext x; simp [le_iff_eq_or_lt]
  have hc' := continuousWithinAt_insert_self.mpr (hc.isRightContinuous (τ w))
  rw [e] at hc'
  exact (show Tendsto f (𝓝[Ici (τ w)] (τ w)) (𝓝 (f (τ w))) from hc').comp h

def roundedGood (X Y : Paths.Process Ω) (τ : Ω → ℝ≥0) (B K : ℝ) (n : ℕ) : Set Ω :=
  {w | w ∈ massCap X Y (Unified.Shift.up τ n w) B ∧
    w ∈ massExceeds X Y (Unified.Shift.up τ n w) 2 K}

theorem eventual_round_good {w : Ω}
    (hc : IsCadlag (massDifference X Y w))
    (hlo : 1/2 < massDifference X Y w (τ w))
    (hhi : massDifference X Y w (τ w) < B)
    {s : ℝ≥0} (hs : τ w < s) (ht : s ≤ 2) (hk : K < massDifference X Y w s) :
    ∀ᶠ n in atTop, w ∈ roundedGood X Y τ B K n := by
  have h := round_right (τ := τ) hc w
  have h₁ := h.eventually (lt_mem_nhds hlo)
  have h₂ := h.eventually (gt_mem_nhds hhi)
  have h₃ := (Unified.Shift.up_limit τ w).eventually (gt_mem_nhds hs)
  filter_upwards [h₁,h₂,h₃] with n hn₁ hn₂ hn₃
  exact ⟨⟨hn₁.le,hn₂.le⟩,⟨s,⟨hn₃.le,ht⟩,hk⟩⟩

theorem eventual_round_prob [IsProbabilityMeasure Q]
    (ad : ∀ t, Measurable[F t] (fun w => massDifference X Y w t))
    (cad : ∀ᵐ w ∂Q, IsCadlag (massDifference X Y w))
    (cut : CutMassTailBound Q F X Y q B C) (hk : B < K)
    (stop : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) (bound : ∀ w, τ w ≤ 2) :
    Q {w | ∀ᶠ n in atTop, w ∈ roundedGood X Y τ B K n} ≤ ENNReal.ofReal (2*C*K^(1-q)) := by
  let A (n : ℕ) := ⋂ k : ℕ, ⋂ (_ : n ≤ k), roundedGood X Y τ B K k
  have mono : Monotone A := by
    intro n k hk
    intro w hw
    simp only [A,mem_iInter] at hw ⊢
    exact fun j hj => hw j (hk.trans hj)
  have read : {w | ∀ᶠ n in atTop, w ∈ roundedGood X Y τ B K n} = ⋃ n, A n := by
    ext w
    simp [A,eventually_atTop]
  have hA (n : ℕ) : Q (A n) ≤ ENNReal.ofReal (2*C*K^(1-q)) := by
    refine (measure_mono (iInter_subset_of_subset n (iInter_subset _ le_rfl))).trans ?_
    exact finite_stop_tail ad cad cut hk (Unified.Shift.up_stop stop n)
      (Unified.Shift.up_count τ n) Subset.rfl
      (by rintro r ⟨w,rfl⟩; exact round_upper bound n w)
  rw [read,mono.measure_iUnion]
  exact iSup_le hA

end Unified.Local16
#print axioms Unified.Local16.eventual_round_prob
