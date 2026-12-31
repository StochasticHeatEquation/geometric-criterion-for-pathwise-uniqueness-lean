import Actual.EndpointClock
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild SHEClosed.Joint
  SHEClosed.Conditional SHEClosed.Weighted
open scoped ENNReal NNReal Topology
noncomputable section
namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X : Paths.Process Ω} {μ : FiniteMeasure ℝ} {M : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {x : ℝ}

theorem approach {T : ℝ≥0} (ht : 0 < T) :
    ∃ s : ℕ → ℝ≥0, (∀ n, s n < T) ∧ Tendsto s atTop (𝓝[<] T) := by
  have := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  obtain ⟨s,hs⟩ := exists_seq_tendsto (𝓝[<] T)
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hs.eventually self_mem_nhdsWithin)
  exact ⟨fun k => s (k+n),fun k => hn _ (Nat.le_add_left _ _),hs.comp (tendsto_add_atTop_nat n)⟩

def back (X : Paths.Process Ω) (T : ℝ≥0) (x : ℝ) (s : ℝ≥0) (ω : Ω) :=
  HeatStart.evolve (X s ω) (T-s : ℝ) x

def endpoint (μ : FiniteMeasure ℝ) (T : ℝ≥0) (x : ℝ) (M : ℝ≥0 → Ω → ℝ) (ω : Ω) :=
  HeatStart.evolve μ T x + M T ω

structure Trace (P : Measure Ω) (F : Filtration ℝ≥0 m) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (T : ℝ≥0) (x : ℝ) (M : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : Adapted F M
  cadlag : ∀ ω, IsCadlag (fun s => M s ω)
  zero : ∀ᵐ ω ∂P, M 0 ω = 0
  peak : (∫⁻ ω, Tail.maximum 0 T M ω ∂P) ≠ ∞
  left : ∀ᵐ ω ∂P, Tendsto (fun s => M s ω) (𝓝[<] T) (𝓝 (M T ω))
  heat : ∀ s < T, back X T x s =ᵐ[P] fun ω => HeatStart.evolve μ T x + M s ω

theorem Trace.positive (h : Trace P F μ X T x M) (ht : 0 < T) :
    ∀ᵐ ω ∂P, 0 ≤ endpoint μ T x M ω := by
  obtain ⟨s,hs,hl⟩ := approach ht
  filter_upwards [h.left,ae_all_iff.mpr (fun n => h.heat _ (hs n))] with ω hw he
  apply ge_of_tendsto ((hw.comp hl).const_add (HeatStart.evolve μ T x))
  filter_upwards with n
  rw [Function.comp_apply,← he n]
  exact HeatStart.nonneg _ _ _

theorem Trace.L1 (h : Trace P F μ X T x M) :
    Tendsto (fun s => ∫⁻ ω, ‖back X T x s ω - endpoint μ T x M ω‖ₑ ∂P)
      (𝓝[<] T) (𝓝 0) := by
  let B := Tail.maximum 0 T M
  have hb := Tail.maximum_meas h.adapted h.cadlag 0 T
  have hi : (∫⁻ ω, B ω + B ω ∂P) ≠ ∞ := by
    rw [lintegral_add_left hb]
    exact ENNReal.add_ne_top.mpr ⟨h.peak,h.peak⟩
  have h₁ (s : ℝ≥0) (hs : s ≤ T) (ω : Ω) (hz : M 0 ω = 0) : ‖M s ω‖ₑ ≤ B ω := by
    refine le_iSup₂_of_le (s:ℝ) ⟨s.val_nonneg,hs⟩ ?_
    simp [hz]
  have ht : Tendsto (fun s => ∫⁻ ω, ‖M s ω - M T ω‖ₑ ∂P) (𝓝[<] T) (𝓝 (∫⁻ _ : Ω, (0:ℝ≥0∞) ∂P)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
    · exact Eventually.of_forall fun s =>
        ((h.adapted.measurable (i:=s)).sub (h.adapted.measurable (i:=T))).eNorm
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards [h.zero] with ω hz
      exact eNorm_sub_le.trans (add_le_add (h₁ s (mem_Iio.mp hs).le ω hz) (h₁ T le_rfl ω hz))
    · filter_upwards [h.left] with ω hw
      simpa using (hw.sub_const (M T ω)).eNorm
  rw [lintegral_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  apply lintegral_congr_ae
  filter_upwards [h.heat s hs] with ω he
  rw [he,endpoint,add_sub_add_left_eq_sub]

theorem Trace.bound {u : Paths.Field Ω} {a γ k q C : ℝ}
    (h : Trace P F μ X T x M) (ht : 0 < T) (path : Paths.WeakData P F a μ X u)
    (hs : ∀ s, ∃ J, Operator P X s J ∧ SmoothedBound P μ J s k γ q C) :
    eLpNorm (fun ω => endpoint μ T x M ω - HeatStart.evolve μ T x) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (C * ((T:ℝ)^k + (T:ℝ)^(k*(1-γ))*HeatStart.evolve μ T x^γ)) := by
  obtain ⟨s,hs',hl⟩ := approach ht
  have hm (t : ℝ≥0) := (h.adapted.measurable (i:=t)).aestronglyMeasurable (μ:=P)
  simp only [endpoint,add_sub_cancel_left]
  apply (Lp.eLpNorm_lim_le_liminf_eLpNorm (p:=ENNReal.ofReal q) (fun n => hm (s n)) _ (hm T)
    (h.left.mono fun ω hw => hw.comp hl)).trans
  apply le_trans (b:=liminf (fun _ : ℕ => ENNReal.ofReal (C * ((T:ℝ)^k + (T:ℝ)^(k*(1-γ))*HeatStart.evolve μ T x^γ))) atTop) _ (liminf_const _).le
  refine liminf_le_liminf ?_
  filter_upwards with n
  obtain ⟨J,op,hb⟩ := hs (s n)
  have he : M (s n) =ᵐ[P] J (onTime (s n) (MildKernel.φ T x)) := by
    filter_upwards [h.heat _ (hs' n),op.smoothed path.cadlag path.initial
      (NNReal.coe_lt_coe.mpr (hs' n)) x] with ω h1 h2
    exact add_left_cancel (h1.symm.trans h2)
  rw [eLpNorm_congr_ae he]
  exact unscale (NNReal.coe_pos.mpr ht) (HeatStart.nonneg μ T x) _ _ (hb _ (hs' n) x)

end SHEClosed.Actual
