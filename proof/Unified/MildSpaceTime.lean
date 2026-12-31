import Unified.MildDensity
import Unified.MildSource
import Unified.MildTimeAverage
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Mild
open Unified.Gaussian
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ≥0} {X : Paths.Process Ω}
open Unified.HeatStart Unified.MildKernel SheTheorem ProbabilityTheory
open scoped BoundedContinuousFunction
variable {J : Test → Ω → ℝ} {μ : FiniteMeasure ℝ} {Y : Clock.Trajectory}

theorem Source.path_right (G : Source) (hy : IsCadlag Y) (s : ℝ) :
    ContinuousWithinAt (fun r : ℝ => pair (Y r.toNNReal) (G.slice r)) (Ici s) s := by
  have hr : Tendsto (fun t : ℝ => t.toNNReal) (𝓝[≥] s) (𝓝[≥] s.toNNReal) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_real_toNNReal.continuousWithinAt,
      mem_of_superset self_mem_nhdsWithin (fun _ ht => Real.toNNReal_mono ht)⟩
  have hy' := (continuousWithinAt_Ioi_iff_Ici.mp (hy.isRightContinuous _)).tendsto.comp hr
  have hp := FiniteMeasure.tendsto_integral_of_continuous_of_norm_le G.B
    (G.slice s).continuous (G.bound s) hy'
  have hm := ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).tendsto _).comp hy'
  have hd := ((G.slice_cont.tendsto s).sub (tendsto_const_nhds (x := G.slice s))).norm
  rw [sub_self,norm_zero] at hd
  have hh := (hd.mono_left (nhdsWithin_le_nhds (s := Ici s))).mul hm
  rw [zero_mul] at hh
  have h : Tendsto (fun t : ℝ => pair (Y t.toNNReal) (G.slice t) - pair (Y t.toNNReal) (G.slice s))
      (𝓝[≥] s) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hh
    have hi (r : ℝ) : Integrable (G.slice r) (Y t.toNNReal : Measure ℝ) :=
      (integrable_const G.B).mono' (G.slice r).continuous.aestronglyMeasurable
        (ae_of_all _ (G.bound r))
    unfold pair
    rw [← integral_sub (hi t) (hi s)]
    exact Clock.pairing_bound (g := fun x => G.slice t x - G.slice s x)
      (fun x => (G.slice t - G.slice s).norm_coe_le_norm x) _
  simpa only [sub_add_cancel,zero_add,Function.comp_def,pair,ContinuousWithinAt] using h.add hp

theorem Source.path_bound (G : Source) (hy : IsCadlag Y) (T : ℝ≥0) :
    ∃ B : ℝ, ∀ s ∈ Ioc (0:ℝ) T, ‖pair (Y s.toNNReal) (G.slice s)‖ ≤ B := by
  obtain ⟨L,hL⟩ := Clock.below_some_level hy T
  exact ⟨G.B * L, fun s hs => (Clock.pairing_bound (G.bound s) _).trans
    (mul_le_mul_of_nonneg_left (hL s.toNNReal
      ⟨bot_le,Real.toNNReal_le_iff_le_coe.mpr hs.2⟩).le G.pos)⟩

theorem Operator.restrict (op : Operator P X T J) {t : ℝ≥0} (ht : t ≤ T) : Operator P X t J :=
  ⟨op.zero,op.add,op.limit,fun h h' => op.weak h (h'.trans ht)⟩

theorem Operator.spacetime (op : Operator P X T J)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hi : ∀ᵐ ω ∂P, X 0 ω = μ) (G : Source) :
    Good (G.potential T) ∧ ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ => pair (X s.toNNReal ω) (G.slice s)) (Ioc (0:ℝ) T) ∧
      (∫ s in Ioc (0:ℝ) T, pair (X s.toNNReal ω) (G.slice s)) =
        pair μ (G.start T) + J (G.potential T) ω := by
  let M := fun (s : ℝ) ω => pair (X s.toNNReal ω) (G.slice s) - pair μ (G.initial s)
  have hm (s : ℝ) (hs : s ∈ Ioc (0:ℝ) T) : M s =ᵐ[P] J (G.kernel s) := by
    have hp := op.restrict (Real.toNNReal_le_iff_le_coe.mpr hs.2)
    filter_upwards [hp.terminal hc hi _ (G.slice_integrable s)] with ω hw
    rw [Real.coe_toNNReal _ hs.1.le] at hw
    exact sub_eq_iff_eq_add'.mpr hw
  have hb (s : ℝ) := Clock.pairing_bound (G.initial_bound s) μ
  have ha : ∀ᵐ ω ∂P, (∀ s ∈ Ioc (0:ℝ) T, ContinuousWithinAt (fun r => M r ω) (Ici s) s) ∧
      ∃ B : ℝ, ∀ s ∈ Ioc (0:ℝ) T, ‖M s ω‖ ≤ B := by
    filter_upwards [hc] with ω hw
    obtain ⟨B,hB⟩ := G.path_bound hw T
    exact ⟨fun s _ => (G.path_right hw s).sub (G.initial_pair_cont μ).continuousWithinAt,
      B + G.B * μ.mass,fun s hs => (norm_sub_le _ _).trans (add_le_add (hB s hs) (hb s))⟩
  obtain ⟨hg,he⟩ := op.time_average (fun s _ => (backward_good _ _ _).1)
    (fun s _ z => (backward_bound _ _ _ z).trans (G.slice_bound s)) G.kernel_right hm ha
  refine ⟨hg,?_⟩
  filter_upwards [hc,he] with ω hw hx
  obtain ⟨B,hB⟩ := G.path_bound hw T
  have h1 := integrableOn_of_right_bounded (fun s _ => G.path_right hw s) hB
  have h2 := integrableOn_of_right_bounded (T := T)
    (fun _ _ => (G.initial_pair_cont μ).continuousWithinAt) (fun s _ => hb s)
  refine ⟨h1,?_⟩
  change J (G.potential T) ω = ∫ s in Ioc (0:ℝ) T, M s ω at hx
  unfold M at hx
  rw [integral_sub h1 h2,G.start_eq] at hx
  rw [hx,add_sub_cancel]

def Source.observe (G : Source) (u : Paths.Field Ω) (ω : Ω) (s : ℝ) :=
  ∫ x, G.g (s,x) * (u s.toNNReal ω x : ℝ)

theorem Operator.duality {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {α : ℝ}
    (op : Operator P X T J) (h : Paths.PathData P F α μ X u) (G : Source) :
    Good (G.potential T) ∧ ∀ᵐ ω ∂P, IntegrableOn (G.observe u ω) (Ioc (0:ℝ) T) ∧
      (∫ s in Ioc (0:ℝ) T, G.observe u ω s) = pair μ (G.start T) + J (G.potential T) ω := by
  obtain ⟨hg,he⟩ := op.spacetime h.cadlag h.initial G
  refine ⟨hg,?_⟩
  filter_upwards [he,current_pair h T] with ω hw hp
  have hh : G.observe u ω =ᵐ[volume.restrict (Ioc (0:ℝ) T)]
      fun s => pair (X s.toNNReal ω) (G.slice s) := hp.mono fun s hs => (hs (G.slice s)).symm
  exact ⟨hw.1.congr_fun_ae hh.symm, (integral_congr_ae hh).trans hw.2⟩
end Unified.Mild
