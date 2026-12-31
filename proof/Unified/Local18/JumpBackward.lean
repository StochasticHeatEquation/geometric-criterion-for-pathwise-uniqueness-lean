import Unified.Local18.JumpOrder

/-! Moving heat tests. The uniform derivative estimate extends group 17's
BackwardSimultaneous (038e6d8bf) from horizon one to arbitrary real
horizons. A single filter argument handles both one-sided limits. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18.Jumps
local notation "FM" => FiniteMeasure ℝ
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}
    {t s T : ℝ≥0} {Y : Clock.Trajectory}

open TopologicalSpace Gaussian

theorem heat_variation {T t : ℝ} (ht : T < t) (x : ℝ) :
    ∃ B : ℝ, ∀ s ∈ Icc (0:ℝ) T, ∀ w ∈ Icc (0:ℝ) T, ∀ y,
      ‖MildKernel.φ t x w y - MildKernel.φ t x s y‖ ≤ B * ‖w - s‖ := by
  obtain ⟨C,_,hc⟩ := MildKernel.bounds ht x
  refine ⟨‖-(1/2:ℝ)‖ * C,fun s hs w ht' y => ?_⟩
  refine (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun v => MildKernel.φ t x v y)
    (f':=fun v => -(1/2:ℝ) * deriv (deriv (MildKernel.φ t x v)) y)
    (fun v (hv : v ∈ Icc (0:ℝ) T) => (MildKernel.time_deriv (hv.2.trans_lt ht) x y).hasDerivWithinAt)
    (fun v hv => ?_) hs ht'
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (show ‖deriv (deriv (MildKernel.φ t x v)) y‖ ≤ C from
    (hc v hv y).2.2) (norm_nonneg _)


def backward (Y : Clock.Trajectory) (T x : ℝ) (r : ℝ≥0) :=
  evolve (Y r) (T-r) x

theorem moving {l : Filter ℝ≥0} {η : FM} {R : ℝ} (x : ℝ) (hr : (s:ℝ) < R)
    (hl : l ≤ 𝓝 s) (hy : Tendsto Y l (𝓝 η)) :
    Tendsto (backward Y R x) l (𝓝 (evolve η (R-s) x)) := by
  obtain ⟨b,hsb,hb⟩ := exists_between hr
  obtain ⟨B,hB⟩ := heat_variation hb x
  obtain ⟨C,_,hc⟩ := MildKernel.bounds hb x
  have hs : (s:ℝ) ∈ Icc (0:ℝ) b := ⟨s.val_nonneg,hsb.le⟩
  have cont (t : ℝ) (h : t ∈ Icc 0 b) : Continuous (MildKernel.φ R x t) :=
    (continuous_heatKernel (sub_pos.mpr (h.2.trans_lt hb))).comp (continuous_const.sub continuous_id)
  have he := FiniteMeasure.tendsto_integral_of_continuous_of_norm_le C
    (cont s hs) (fun y => (hc _ hs y).1) hy
  have hcoe := (NNReal.continuous_coe.tendsto s).mono_left hl
  have hm := ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).tendsto _).comp hy
  have hh := (((hcoe.sub_const (s:ℝ)).norm).const_mul B).mul hm
  rw [sub_self,norm_zero,mul_zero,zero_mul] at hh
  have hd : Tendsto (fun r => pair (Y r) (MildKernel.φ R x r) - pair (Y r) (MildKernel.φ R x s))
      l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards [hcoe.eventually (gt_mem_nhds hsb)] with r hrt
    have hr' : (r:ℝ) ∈ Icc (0:ℝ) b := ⟨r.val_nonneg,le_of_lt hrt⟩
    have hi (t : ℝ) (h : t ∈ Icc 0 b) : Integrable (MildKernel.φ R x t) (Y r : Measure ℝ) :=
      (integrable_const C).mono' (cont t h).aestronglyMeasurable
        (ae_of_all _ fun y => (hc t h y).1)
    unfold pair
    rw [← integral_sub (hi _ hr') (hi _ hs)]
    exact Clock.pairing_bound (hB _ hs _ hr') _
  simpa only [backward,pair,sub_add_cancel,zero_add,MildKernel.φ,HeatStart.evolve] using! hd.add he

theorem left_eq (hy : IsCadlag Y) {R : ℝ} (x : ℝ) (hs : 0 < s) (hr : (s:ℝ) < R) :
    Function.leftLim (backward Y R x) s = evolve (Function.leftLim Y s) (R-s) x := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hs⟩
  exact leftLim_eq_of_tendsto (moving x hr nhdsWithin_le_nhds (hy.tendsto_nhdsLT_leftLim s))

theorem backward_jump (hy : IsCadlag Y) (ord : StateOrder Y)
    {R : ℝ} (x : ℝ) (hs : 0 < s) (hr : (s:ℝ) < R) :
    Function.leftLim (backward Y R x) s ≤ backward Y R x s := by
  rw [left_eq hy x hs hr]
  exact integral_mono_measure (ord s hs) (ae_of_all _ fun _ => heatKernel_nonneg _ _)
    (slice_integrable (Y s) (sub_pos.mpr hr) x)

/-- The event is chosen before the time, horizon and location. -/
def Good (Y : Clock.Trajectory) : Prop :=
  IsCadlag Y ∧ StateOrder Y ∧
  ∀ R : ℝ, 0 < R → ∀ x : ℝ, ∀ s : ℝ≥0, (s:ℝ) < R →
    ContinuousWithinAt (backward Y R x) (Ioi s) s ∧
    (0 < s → Function.leftLim (backward Y R x) s = evolve (Function.leftLim Y s) (R-s) x ∧
      Function.leftLim (backward Y R x) s ≤ backward Y R x s)

theorem good (hy : IsCadlag Y) (ord : StateOrder Y) : Good Y := by
  refine ⟨hy,ord,fun R _ x s hr => ⟨?_,fun hs => ⟨left_eq hy x hs hr,backward_jump hy ord x hs hr⟩⟩⟩
  exact moving x hr nhdsWithin_le_nhds (hy.isRightContinuous s).tendsto

end Unified.Local18.Jumps
