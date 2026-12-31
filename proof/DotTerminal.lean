import DotSlice

/-! A common finite block of times and components. The list of pairs
may include arbitrary repetitions. A continuous Polish-valued projection
can retain the entire packed noise and all raw density coordinates. -/
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open Unified Unified.Local16 SheTheorem
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.PathSpace.DotFinite
open SHEClosed.Actual.PathSpace.Group08 Group17.StableArray
open SHEClosed.Actual.Limit DotIntegrals.Recorded G23.Fields G23.Coefficient
open scoped NNReal ENNReal G23.Coefficient.Parameters
noncomputable section
namespace DotIntegrals.Regularization
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
variable {m T : ℕ} {r : Parameters}
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F₀ : Filtration ℝ≥0 mΩ}
    {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)}
open Unified.Mild
open SHEClosed.Conditional (pairing averaged_identity RampLaws)
open SHEClosed.Actual (realRead L1Read LocalField Averaged Tests second flat flat_good
  realized_tests realized_white stable_limit_ramps gaussian_recovery stable_recovery
  rampAt ramp_agrees ramp_good horizon_ibp residual_int residual_cont)
open scoped BoundedContinuousFunction CompactlySupported

variable [∀ n, IsProbabilityMeasure (Pn n)] [IsProbabilityMeasure P]
    {X : ∀ n, Ωn n → Observed slabs m} {L : Ω → Observed slabs m}
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    {U : ∀ n, Fin m → Paths.Field (Ωn n)} {V : Fin m → Paths.Field Ω}
    [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    [F₀.IsComplete P] [F₀.IsRightContinuous] {γ : ℝ}
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)

variable {d : ℕ} {ρ : ErrorRate} {s : ℕ → Scheme r.a} {b : Scheme r.a}
    {ν : ℕ → Fin m → State} {μ : Fin m → State}
    {Y : ∀ n, Fin m → Paths.Process (Ωn n)} {Z : Fin m → Paths.Process Ω}
    {B : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B] [PolishSpace B]

theorem near_error {U : Type*} [MeasurableSpace U] (Q : Measure U)
    (x y : U → ℝ) (a c ε : ℝ) (ha : |a-c| < ε/2) :
    Q {ω | ε < |x ω - (c + y ω)|} ≤ Q {ω | ε/2 < |x ω - a - y ω|} := by
  apply measure_mono
  intro ω h
  change ε < |x ω - (c + y ω)| at h
  change ε/2 < |x ω - a - y ω|
  by_contra! he
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  obtain ⟨h₃,h₄⟩ := abs_lt.mp ha
  exact h.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem slice_proxies (reg : r.Regime s b) (sm : Small ρ)
    (init : ∀ i, Tendsto (fun n => ν n i) atTop (𝓝 (μ i)))
    (hn : ∀ n i, Slice r (s n) ρ (Pn n) (X n) i (ν n i) (Y n i))
    (hl : ∀ i, Slice r b ρ P L i (μ i) (Z i))
    (law : TendstoInDistribution X atTop L Pn P)
    (i : Fin m) (t : ℝ≥0) (ht : 0 < t) (f : ℝ →ᵇ ℝ) (hf : SHEUnified.R2B.Test f) :
    Proxies Pn P (fun n ω => r.append (s n) (X n ω)) (fun ω => r.append b (L ω))
      (fun n ω => Gaussian.pair (Y n i t ω) f) (fun ω => Gaussian.pair (Z i t ω) f) := by
  obtain ⟨T,hT⟩ := exists_nat_ge t
  have hT' : t ≤ ↑(T+1 : ℕ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact hT.trans (le_add_of_nonneg_right zero_le)
  have hp : Proxies Pn P (fun n ω => r.append (s n) (X n ω)) (fun ω => r.append b (L ω))
      (fun n => discrepancy (ν n i) (Y n i) t f) (discrepancy (μ i) (Z i) t f) := by
    apply proxies (idx:=gridIndex) (extended_law reg law)
      (class_read r T i (backward_good t t f)) (packed_cont r)
    intro ε he η hη
    obtain ⟨l,hd,h1,hm⟩ := sm ε he η hη
    exact ⟨l,hd,fun n => (hn n i).error t ht f hf T hT' ε he η l h1 hm,
      (hl i).error t ht f hf T hT' ε he η l h1 hm⟩
  intro ε he η hη
  obtain ⟨p,hp,hn',hl'⟩ := hp _ (half_pos he) η hη
  let c := fun ξ : State => Gaussian.pair ξ (heat f t)
  have hc : Tendsto (fun n => c (ν n i)) atTop (𝓝 (c (μ i))) :=
    FiniteMeasure.tendsto_integral_of_continuous_of_norm_le ‖f‖
      (f:=heat f t) ((heat_cont f).comp (continuous_const.prodMk continuous_id))
      (heat_bound f _) (init i)
  refine ⟨fun z => c (μ i) + p z,continuous_const.add hp,?_,?_⟩
  · filter_upwards [hn',hc.eventually (Metric.ball_mem_nhds (c (μ i)) (half_pos he))] with n hn hc
    have hcn : |c (ν n i) - c (μ i)| < ε/2 := by
      simpa only [Metric.mem_ball,Real.dist_eq] using hc
    exact (near_error (Pn n) (fun ω => Gaussian.pair (Y n i t ω) f)
      (fun ω => p (r.append (s n) (X n ω))) (c (ν n i)) (c (μ i)) ε hcn).trans hn
  · exact (near_error P (fun ω => Gaussian.pair (Z i t ω) f)
      (fun ω => p (r.append b (L ω))) (c (μ i)) (c (μ i)) ε
      (by simpa using half_pos he)).trans hl'

theorem terminal_block (reg : r.Regime s b) (sm : Small ρ)
    (init : ∀ i, Tendsto (fun n => ν n i) atTop (𝓝 (μ i)))
    (hn : ∀ n i, Slice r (s n) ρ (Pn n) (X n) i (ν n i) (Y n i))
    (hl : ∀ i, Slice r b ρ P L i (μ i) (Z i))
    (law : TendstoInDistribution X atTop L Pn P)
    (e : Observed slabs m → B) (he : Continuous e)
    (j : Fin d → Fin m) (t : Fin d → ℝ≥0) (ht : ∀ k, 0 < t k) :
    TendstoInDistribution
      (fun n ω => (e (X n ω),fun k => Y n (j k) (t k) ω)) atTop
      (fun ω => (e (L ω),fun k => Z (j k) (t k) ω)) Pn P := by
  have hm (n : ℕ) : Measurable (fun ω => fun k => Y n (j k) (t k) ω) :=
    measurable_pi_iff.mpr fun k => (hn n (j k)).meas _
  have hl' : Measurable (fun ω => fun k => Z (j k) (t k) ω) :=
    measurable_pi_iff.mpr fun k => (hl (j k)).meas _
  refine SHEUnified.R2B.joint_of_tests (fun n => (hm n).aemeasurable) hl'.aemeasurable ?_
  intro k f hf
  let y := fun n (ω : Ωn n) (p : Fin k × Fin d) =>
    Gaussian.pair (Y n (j p.2) (t p.2) ω) (f p.1)
  let z := fun (ω : Ω) (p : Fin k × Fin d) =>
    Gaussian.pair (Z (j p.2) (t p.2) ω) (f p.1)
  have hy (n : ℕ) (p : Fin k × Fin d) : AEMeasurable (fun ω => y n ω p) (Pn n) :=
    ((G23.FixedProjection.pair_cont (f p.1)).measurable.comp
      ((hn n (j p.2)).meas (t p.2))).aemeasurable
  have hz (p : Fin k × Fin d) : AEMeasurable (fun ω => z ω p) P :=
    ((G23.FixedProjection.pair_cont (f p.1)).measurable.comp
      ((hl (j p.2)).meas (t p.2))).aemeasurable
  have hg := graph_many (extended_law reg law) y z hy hz (fun p =>
    slice_proxies reg sm init hn hl law (j p.2) (t p.2) (ht p.2) (f p.1) (hf p.1))
  exact hg.continuous_comp (show Continuous
    (fun x : Extended slabs m r.p × (Fin k × Fin d → ℝ) =>
      (e x.1.1,fun l a => x.2 (l,a))) from
    (he.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_pi fun l => continuous_pi fun a => (continuous_apply (l,a)).comp continuous_snd))

end DotIntegrals.Regularization
end
