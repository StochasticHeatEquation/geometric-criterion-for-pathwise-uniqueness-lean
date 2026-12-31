import Unified.Hit27.HitMotion27
import Unified.Hit27.HitAttach27

/- Compare every n to one continuous function of the same recorded
   driver and the unmodified density. The null set for a predictable
   representative lives under the space-time measure only.
   Adapted from G23OriginalLimit and Actual/WhiteLaw at 710c9d1. -/
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Local16 SheTheorem TopologicalSpace
open G23.JointLaw Group17.StableArray
open SHEClosed.Actual.Tight hiding State
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude)
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace HitLimit27
open G23.FixedProjection
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
universe u
set_option maxHeartbeats 1400000

open scoped CompactlySupported
open Unified.Mild (Test Good weak_current_pair)
open SHEClosed.Conditional (pairing averaged_identity RampLaws)
open SHEClosed.Actual (LocalField Averaged Tests second flat flat_good realized_tests
    realized_white stable_limit_ramps gaussian_recovery stable_recovery rampAt ramp_agrees
    ramp_good horizon_ibp residual_int residual_cont)
open SHEClosed.Actual.Limit
open SHEClosed.Actual.PathSpace (coords limit_rep)

variable {a γ : ℝ} {b : ℕ → Scheme a} {μ : State} {ν : ℕ → State}
    {D : Type} [MeasurableSpace D] [TopologicalSpace D] [BorelSpace D] [PolishSpace D]
    {r : ℕ → Run.{u} D} {l : Run.{u} D}


section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} [F.IsComplete P] [F.IsRightContinuous]
    {v : Paths.Field Ω} {g : Test}

theorem switch_target (c : Scheme a) (γ : ℝ) (g : Test)
    (hx : represents P readD (SHEClosed.Actual.PathSpace.path v) v)
    (hv : Paths.PredictableField F.predictable v)
    {N : ℕ} {Y : Ω → ℝ} {A : Ω → ArrayR} {ε : ℝ} {η d : ℝ≥0∞}
    (hi : Accurate P address (.power (α:=a)) γ g (slices v) N id A Y
      (target c γ g (slices v)) ε η d) :
    Accurate P address (.power (α:=a)) γ g readD N
      (SHEClosed.Actual.PathSpace.path v) A Y (target c γ g readD) ε η d := by
  intro K m he
  have hp := SHEClosed.Actual.Limit.compare (.power (α:=a)) γ g coords hx hv N K m A address
  have hc := SHEClosed.Actual.Limit.compare c γ g coords hx hv N K m A address
  refine le_trans (measure_mono_ae ?_) (hi K m (le_trans (measure_mono_ae ?_) he))
  · filter_upwards [hp] with ω hw
    simp only [hw.1,id_eq,imp_self]
  · filter_upwards [hp,hc] with ω hw hz
    simp only [hw.2.1,id_eq]
    exact fun h => h.trans_eq (eLpNorm_congr_ae (hz.2.2.2.symm.sub EventuallyEq.rfl))

theorem white_power_stencil {W : WhiteNoise P F} {A : Ω → ArrayR}
    (c : Scheme 2) (ha : Admissible 2 γ) (hv : Paths.PredictableField F.predictable v)
    (hw : Gaussian.Multiplier W 1 (amplitude c γ v)) (hA : WhiteRecord W address A)
    (hg : Good g) (N : ℕ) {ε : ℝ} (he : 0 < ε) {η d : ℝ≥0∞}
    (hd : d ≤ 1) (hd' : whiteModulus ε d ≤ η) :
    Accurate P address (.power (α:=2)) γ g (slices v) N id A
      (hw.noise N g) (target c γ g (slices v)) ε η d := by
  let f := target c γ g (slices v)
  have hfield : Gaussian.integrand 1 (amplitude c γ v) g = sample f := by
    funext s ω x
    cases c <;> simp [sample,f,Gaussian.integrand,amplitude,target,finalValue,slices]
  have hp : PredictableField F (sample f) :=
    hfield ▸ Gaussian.predictable_integrand hw.predictable 1 hg.1
  have hl : LocallySquareIntegrable P (sample f) := hfield ▸ hw.testLocal hg
  have hnoise : hw.noise N g = fun ω => Real.sqrt 2 * localIntegral W hp hl N ω := by
    funext ω
    simp only [Gaussian.Multiplier.noise,dite_eq_left hg]
    congr 2
  intro K m hm
  rw [hnoise]
  exact (white_risk W (target_borel c ha hg hv) (fun _ => simple_meas ..)
    hp hl (eval_proxy hA .power ha hg hv N K m) hd hm he).trans hd'
end

def SignalAt (b : Scheme a) (γ : ℝ) (tiles : D → ArrayR)
    (modulus : ℝ → ℝ≥0∞ → ℝ≥0∞) (q : Run.{u} D) (H : NoiseOf q) :=
  GoodField q ∧ Tests q.S.P H ∧
    ∀ (N : ℕ) (g : Test), Good g → Measurable (H N g) ∧
      ∀ ε : ℝ, 0 < ε → ∀ η d : ℝ≥0∞, d ≤ 1 → modulus ε d ≤ η →
        Accurate q.S.P address (.power (α:=a)) γ g readD N q.field (tiles ∘ q.A) (H N g)
          (target b γ g readD) ε η d

variable {tiles : D → ArrayR} {m : ℝ → ℝ≥0∞ → ℝ≥0∞}
    {Hn : ∀ n, NoiseOf (r n)} {H : NoiseOf l}

/-- Approximate on a common spatial and temporal grid, for the same
bounded deterministic multiplier on both sides. -/
theorem varying_joint (hc : Continuous tiles) (hsmall : Small m) (ha : Admissible a γ)
    (hb : Toward b γ)
    (hn : ∀ n, SignalAt (b n) γ tiles m (r n) (Hn n)) (hl : SignalAt (.power (α:=a)) γ tiles m l H)
    (hr : JointRaw r l) (N : ℕ) (g : Test) (hg : Good g) :
    TendstoInDistribution (fun n ω => ((r n).field ω,Hn n N g ω)) atTop
      (fun ω => (l.field ω,H N g ω)) (fun n => (r n).S.P) l.S.P := by
  unfold JointRaw at hr
  let := metrizableSpaceMetric (Raw D)
  have hraw : TendstoInDistribution (fun n => (r n).field) atTop l.field
      (fun n => (r n).S.P) l.S.P := by
    have hh := hr.continuous_comp (show Continuous (Prod.fst : Raw D → Density) from continuous_fst)
    exact hh
  have hproj : Continuous (fun z : Raw D × ℝ => (z.1.1,z.2)) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  suffices hs : TendstoInDistribution (fun n ω => ((r n).raw ω,Hn n N g ω)) atTop
      (fun ω => (l.raw ω,H N g ω)) (fun n => (r n).S.P) l.S.P from hs.continuous_comp hproj
  apply graph_law hr (fun n => ((hn n).2.2 N g hg).1.aemeasurable)
    (hl.2.2 N g hg).1.aemeasurable
  intro ε he η hη
  obtain ⟨d,hd,h1,hmod⟩ := hsmall ε he η hη
  obtain ⟨K,j,hK⟩ := net (l.S.P.map l.field) (.power (α:=a)) ha hg coords N hd hd
  let U := stencil (.power (α:=a)) γ g readD N K j
  let bad := {x | d ≤ gap a N (target (.power (α:=a)) γ g readD x) (U x)}
  have hclosed : IsClosed bad := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro x hx
    have hs : Tendsto (fun y => gap a N (U y) (U x)) (𝓝 x) (𝓝 0) :=
      simple_cont (.power (α:=a)) ha.pos ha.sub.le ha.lower.le ha.low ha.high hg coords x N K j
    exact (gap_event ha.lower.le (target_cont (.power (α:=a)) ha hg coords x N) hs
      (lt_of_not_ge hx)).mono fun _ hy => not_le.mpr hy
  change (l.S.P.map l.field) bad < d at hK
  rw [Measure.map_apply_of_aemeasurable hraw.aemeasurable_limit hclosed.measurableSet] at hK
  let s := fun n => {x | d ≤ gap a N (target (b n) γ g readD x) (U x)}
  have hlim : limsup (fun n => (r n).S.P ((r n).field ⁻¹' s n)) atTop ≤
      l.S.P (l.field ⁻¹' bad) := by
    apply moving_limsup hraw
    intro x hx
    have hc' : Tendsto (fun y => gap a N (U y) (U x)) (𝓝 x) (𝓝 0) :=
      simple_cont (.power (α:=a)) ha.pos ha.sub.le ha.lower.le ha.low ha.high hg coords x N K j
    exact (gap_event ha.lower.le (joint_target hb ha hg coords x N)
      (hc'.comp tendsto_snd) (lt_of_not_ge hx)).mono fun _ hy => not_le.mpr hy
  have hevent := eventually_lt_of_limsup_lt (hlim.trans_lt hK)
  refine ⟨fun z => proxy address (.power (α:=a)) γ g readD N K j (z.1,tiles z.2),
    (proxy_cont address (.power (α:=a)) ha hg coords N K j).comp
      (continuous_fst.prodMk (hc.comp continuous_snd)),?_,
    (hl.2.2 N g hg).2 ε he η d h1 hmod K j hK.le⟩
  exact hevent.mono fun n hb => ((hn n).2.2 N g hg).2 ε he η d h1 hmod K j hb.le

theorem varying_ramps (hc : Continuous tiles) (hsmall : Small m) (ha : Admissible a γ)
    (hb : Toward b γ)
    (hn : ∀ n, SignalAt (b n) γ tiles m (r n) (Hn n)) (hl : SignalAt (.power (α:=a)) γ tiles m l H)
    (hr : JointRaw r l) (f : ℝ →ᵇ ℝ) :
    RampLaws (fun n => (r n).S.P) l.S.P (fun n => (r n).field) l.field
      (fun n => rampAt (Hn n) f) (rampAt H f) := by
  intro s hs
  obtain ⟨N,hN⟩ := exists_nat_gt (s : ℝ)
  have ht : (s:ℝ) ≤ (↑(N:ℝ≥0):ℝ) := by simpa using hN.le
  have hu := varying_joint hc hsmall ha hb hn hl hr N _ (ramp_good (s:ℝ).toNNReal f)
  refine hu.congr ?_ ?_
  · intro n
    filter_upwards [ramp_agrees (hn n).2.1 f hs ht] with ω hω
    exact Prod.ext rfl hω
  · filter_upwards [ramp_agrees hl.2.1 f hs ht] with ω hω
    exact Prod.ext rfl hω

theorem varying_average (hc : Continuous tiles) (hsmall : Small m) (ha : Admissible a γ)
    (hb : Toward b γ)
    (hn : ∀ n, SignalAt (b n) γ tiles m (r n) (Hn n)) (hl : SignalAt (.power (α:=a)) γ tiles m l H)
    (hr : JointRaw r l) (h : Tendsto ν atTop (𝓝 μ))
    (hav : ∀ n, Averaged (r n).S.P (ν n) (r n).u (Hn n)) :
    Averaged l.S.P μ l.u H := by
  intro f hf
  let p := f.toBoundedContinuousFunction
  let g := second f hf
  have ht := hl.2.1
  have he := averaged_identity (fun n => (r n).field) l.field (pairing readD p)
    (pairing readD g) _ _ _ _ (FiniteMeasure.tendsto_integral p h)
    (fun n => read_average (hn n).1 (hav n) f hf)
    (fun s hs => residual_cont coords.toL1Read hs.le p g)
    (ae_of_all _ fun ω n => residual_int coords.toL1Read (Nat.cast_nonneg n) p g (l.field ω))
    (fun n => horizon_ibp (Hn n) (fun t => Hn n t (flat p)) p
      ((hn n).2.1.path p) ((hn n).2.1.zero p) ((hn n).2.1.blocks p))
    (horizon_ibp H (fun t => H t (flat p)) p (ht.path p) (ht.zero p) (ht.blocks p))
    (varying_ramps hc hsmall ha hb hn hl hr p)
  filter_upwards [he,limit_rep hl.1.1 hl.1.2] with ω hw hrep
  have eq (u : ℝ →ᵇ ℝ) : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      pairing readD u (l.field ω) t = ∫ y, (l.u t.toNNReal ω y : ℝ) * u y := by
    filter_upwards [hrep] with s hs
    apply integral_congr_ae
    filter_upwards [hs] with y hy
    exact congrArg (fun x : ℝ≥0 => (x : ℝ) * u y) hy
  filter_upwards [hw,eq p,ae_restrict_mem measurableSet_Ioi] with t h1 h2 ht'
  rw [h2,intervalIntegral.integral_of_le (mem_Ioi.mp ht').le,
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (eq g))] at h1
  exact h1

end HitLimit27
