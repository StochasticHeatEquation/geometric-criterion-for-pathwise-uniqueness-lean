import DotTested

/-! Integrated residual, with moving coefficients, retaining all density
and driver observations. There is no use of pointwise time evaluation as
a continuous map on L¹. -/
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
    {Hn : ∀ n, Noise (Ωn n)} {H : Noise Ω}
    {ρ : ErrorRate} {i : Fin m} {ν : ℕ → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ}
    {s : ℕ → Scheme r.a} {b : Scheme r.a}

theorem tested_law (reg : r.Regime s b) (sm : Small ρ)
    (hn : ∀ n, Tested r (s n) ρ (Pn n) (X n) i (Hn n)) (hl : Tested r b ρ P L i H)
    (law : TendstoInDistribution X atTop L Pn P) (T : ℕ) {g : Test} (hg : Good g) :
    TendstoInDistribution (fun n ω => (X n ω,Hn n (↑(T+1 : ℕ)) g ω)) atTop
      (fun ω => (L ω,H (↑(T+1 : ℕ)) g ω)) Pn P := by
  let := metrizableSpaceMetric (Extended slabs m r.p)
  have he := extended_law reg law
  have hp : Continuous (fun z : Extended slabs m r.p × ℝ => (z.1.1,z.2)) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have hs := graph_law he (Y:=fun n => Hn n (↑(T+1 : ℕ)) g) (Y':=H (↑(T+1 : ℕ)) g)
    (fun n => ((hn n).meas T g hg).aemeasurable) (hl.meas T g hg).aemeasurable
    (proxies (idx:=gridIndex) he (class_read r T i hg) (packed_cont r) (by
      intro ε hε η hη
      obtain ⟨d,hd,h1,hm⟩ := sm ε hε η hη
      exact ⟨d,hd,fun n => (hn n).error T g hg ε hε η d h1 hm,hl.error T g hg ε hε η d h1 hm⟩))
  exact hs.continuous_comp hp

theorem tested_ramps (reg : r.Regime s b) (sm : Small ρ)
    (hn : ∀ n, Tested r (s n) ρ (Pn n) (X n) i (Hn n)) (hl : Tested r b ρ P L i H)
    (law : TendstoInDistribution X atTop L Pn P) (f : ℝ →ᵇ ℝ) :
    RampLaws Pn P X L (fun n => rampAt (Hn n) f) (rampAt H f) := by
  intro q hq
  obtain ⟨T,hT⟩ := exists_nat_gt (q : ℝ)
  have ht : (q:ℝ) ≤ (↑(↑(T+1 : ℕ) : ℝ≥0):ℝ) := by
    exact hT.le.trans (by norm_cast; omega)
  have hu := tested_law reg sm hn hl law T (ramp_good (q:ℝ).toNNReal f)
  refine hu.congr ?_ ?_
  · intro n
    filter_upwards [ramp_agrees (hn n).tests f hq ht] with ω hω
    exact Prod.ext rfl hω
  · filter_upwards [ramp_agrees hl.tests f hq ht] with ω hω
    exact Prod.ext rfl hω

theorem read_average (hr : Realized P F₀ L V) (he : Averaged P μ (V i) H)
    (f : C_c(ℝ,ℝ)) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      pairing (view i) f.toBoundedContinuousFunction (L ω) t =
        (∫ y, f y ∂μ) +
        1/2 * (∫ s in (0:ℝ)..t, pairing (view i) (second f hf) (L ω) s) +
        H t.toNNReal (flat f.toBoundedContinuousFunction) ω := by
  filter_upwards [he f hf,hr.rep i] with ω hw hrep
  have eq (g : ℝ →ᵇ ℝ) : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      pairing (view i) g (L ω) t = ∫ y, (V i t.toNNReal ω y : ℝ) * g y := by
    filter_upwards [hrep] with s hs
    apply integral_congr_ae
    filter_upwards [hs] with y hy
    exact congrArg (fun x : ℝ≥0 => (x : ℝ) * g y) hy
  filter_upwards [hw,eq f.toBoundedContinuousFunction,ae_restrict_mem measurableSet_Ioi]
    with t h1 h2 ht
  rw [h2,intervalIntegral.integral_of_le (mem_Ioi.mp ht).le,
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (eq (second f hf)))]
  exact h1

theorem tested_average (reg : r.Regime s b) (sm : Small ρ)
    (hn : ∀ n, Tested r (s n) ρ (Pn n) (X n) i (Hn n)) (hl : Tested r b ρ P L i H)
    (law : TendstoInDistribution X atTop L Pn P)
    (rn : ∀ n, Realized (Pn n) (Fn n) (X n) (U n)) (rl : Realized P F₀ L V)
    (h : Tendsto ν atTop (𝓝 μ)) (hav : ∀ n, Averaged (Pn n) (ν n) (U n i) (Hn n)) :
    Averaged P μ (V i) H := by
  intro f hf
  let p := f.toBoundedContinuousFunction
  let g := second f hf
  have ht := hl.tests
  have he := averaged_identity X L (pairing (view i) p) (pairing (view i) g)
    _ _ _ _ (FiniteMeasure.tendsto_integral p h)
    (fun n => read_average (rn n) (hav n) f hf)
    (fun q hq => residual_cont (view_read i) hq.le p g)
    (ae_of_all _ fun ω n => residual_int (view_read i) (Nat.cast_nonneg n) p g (L ω))
    (fun n => horizon_ibp (Hn n) (fun t => Hn n t (flat p)) p
      ((hn n).tests.path p) ((hn n).tests.zero p) ((hn n).tests.blocks p))
    (horizon_ibp H (fun t => H t (flat p)) p (ht.path p) (ht.zero p) (ht.blocks p))
    (tested_ramps reg sm hn hl law p)
  filter_upwards [he,rl.rep i] with ω hw hrep
  have eq (u : ℝ →ᵇ ℝ) : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      pairing (view i) u (L ω) t = ∫ y, (V i t.toNNReal ω y : ℝ) * u y := by
    filter_upwards [hrep] with s hs
    apply integral_congr_ae
    filter_upwards [hs] with y hy
    exact congrArg (fun x : ℝ≥0 => (x : ℝ) * u y) hy
  filter_upwards [hw,eq p,ae_restrict_mem measurableSet_Ioi] with t h1 h2 ht'
  rw [h2,intervalIntegral.integral_of_le (mem_Ioi.mp ht').le,
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (eq g))] at h1
  exact h1

end DotIntegrals.Regularization
end
