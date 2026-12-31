import Unified.LipMild
import Unified.Local16.RegBoundsActual
import Unified.Local16.UniformClockRootPaths
import Unified.Local18.JumpPin
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
open SheTheorem Stable Gaussian
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
structure WeakCutWhite (W : WhiteNoise P F) (b : ℝ → ℝ → ℝ) (μ : FiniteMeasure ℝ)
    (Z : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  paths : Paths.WeakData P F 2 μ Z u
  equation : ∀ f, IsTest f → ∃ (hp : PredictableField F (testField b u f))
      (hl : LocallySquareIntegrable P (testField b u f)),
    Shift.Dynamics P (fun _ => μ) Z f (fun t ω => Real.sqrt 2 * localIntegral W hp hl t ω)
end Unified.Couple

section
open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
open Gaussian Stable Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {b : ℝ → ℝ → ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {a : Index} {D : MarkedPRM a P F}


theorem WeakCutWhite.amp_equation (h : WeakCutWhite W b μ X u)
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (f : ℝ → ℝ) (hf : IsTest f) :
    ∃ (hp : PredictableField F (integrand 1 (amp b u) (fun p => f p.2)))
      (hl : LocallySquareIntegrable P (integrand 1 (amp b u) (fun p => f p.2))),
      Dynamics P (fun _ => μ) X f (fun t ω => Real.sqrt 2 * localIntegral W hp hl t ω) := by
  have he : integrand 1 (amp b u) (fun p => f p.2) = testField b u f := by
    funext t ω x
    simp only [integrand,amp,testField,Real.rpow_one,Real.coe_toNNReal _ (hn _ _)]
  rw [he]
  exact h.equation f hf

end Unified.Couple
end
end

section
open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
open Gaussian Stable Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {b : ℝ → ℝ → ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {a : Index} {D : MarkedPRM a P F}

open Unified.Clock
variable {C : ℝ}
theorem WeakCutWhite.local_budget (h : WeakCutWhite W b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (hC : 0 ≤ C)
    (L R : ℕ) (T : ℝ≥0) (hd : ∀ y, ‖deriv (deriv (test R)) y‖ ≤ C) :
    ∃ A : Ω → ℝ≥0∞, AEMeasurable A P ∧
      (∫⁻ ω, A ω ∂P) ≤ ENNReal.ofReal (cap C T L ^ 2) ∧
      ∀ᵐ ω ∂P, Below (fun s => X s ω) T L →
        (∫⁻ p in {p : ℝ × ℝ | |p.2| ≤ (R : ℝ)}, power (amp b u) (2*1) ω p ∂spaceTime T) ≤ A ω := by
  have ht : IsTest (test R) := test_smooth R
  obtain ⟨_,hL,he⟩ := h.amp_equation hn _ ht
  let H := integrand 1 (amp b u) (fun p => test R p.2)
  have hH : PredictableField F H := predictable_integrand (amp_pred hb h.paths.predictable) 1
    (ht.1.continuous.measurable.comp measurable_snd)
  obtain ⟨A,hm,hbudget,ha⟩ := walsh_clock W hH hL (cap_pos hC T L) T
  refine ⟨A,hm,hbudget,?_⟩
  filter_upwards [ha,he,h.paths.initial] with ω haw hew hinit
  intro low
  have hγ : (0:ℝ) ≤ 1 := zero_le_one
  refine (energy_core hγ (amp b u) (amp_pred hb h.paths.predictable) ω T R).trans (haw ?_)
  intro t ht'
  apply noise_lt_cap (ω := ω) hC hd ht' low
  rw [hinit]
  exact (hew.2 t).2.2.2

theorem WeakCutWhite.clock (h : WeakCutWhite W b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (∫⁻ p, power (amp b u) (2*1) ω p ∂spaceTime T) < ∞ := by
  obtain ⟨C,hC,hd⟩ := test_second_bound
  have hbound (R : ℕ) (y : ℝ) : ‖deriv (deriv (test R)) y‖ ≤ C := by
    refine (hd R y).trans (div_le_self hC ?_)
    nlinarith [Nat.cast_nonneg (α := ℝ) R]
  choose A hm he hc using fun L R => h.local_budget hb hn hC L R T (hbound R)
  refine finite_of_local_bounds T (amp b u) (2*1) h.paths.cadlag
    (ae_of_all _ fun ω => (measurable_power (amp_pred hb h.paths.predictable) _ ω).aemeasurable)
    A hm (fun L => ⟨_, ENNReal.ofReal_lt_top, Eventually.of_forall (he L)⟩) ?_
  filter_upwards [ae_all_iff.mpr (fun L => ae_all_iff.mpr (hc L))] with ω hw
  exact fun L low => Eventually.of_forall (fun R => hw L R low)

theorem WeakCutWhite.global_clock (h : WeakCutWhite W b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power (amp b u) (2*1) ω p ∂spaceTime T) < ∞ := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => h.clock hb hn n)] with ω hw
  intro T
  obtain ⟨n,hn⟩ := exists_nat_gt T
  refine lt_of_le_of_lt (lintegral_mono' ?_ le_rfl) (hw n)
  exact Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right
    (NNReal.coe_le_coe.mpr hn.le)) le_rfl) le_rfl

end Unified.Couple
end
end

section
open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
open Gaussian Stable Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {b : ℝ → ℝ → ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {a : Index} {D : MarkedPRM a P F}

open Unified.Mild

theorem WeakCutWhite.operator (h : WeakCutWhite W b μ X u)
    (hbm : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r)
    (T : ℝ≥0) :
    ∃ J, Operator P X T J ∧ ∀ f, Good f →
      ∃ (hH : PredictableField F (integrand 1 (amp b u) f))
        (hL : LocallySquareIntegrable P (integrand 1 (amp b u) f)),
        J f =ᵐ[P] fun ω => Real.sqrt 2 * localIntegral W hH hL T ω := by
  have hc := h.global_clock hbm hn
  have hpredict := amp_pred hbm h.paths.predictable
  have w : WhiteInput W 1 (amp b u) := ⟨hpredict,zero_le_one,
    fun t => hc.mono fun _ hw => hw t⟩
  refine ⟨w.noise T, ⟨w.noise_zero T,fun hf hg => w.noise_add hf hg T,
    fun hf hb hg hl => w.noise_limit hf hb hg hl T,?_⟩,?_⟩
  · intro s t hs ht φ hf
    obtain ⟨_,hL,he⟩ := h.amp_equation hn φ hf
    obtain ⟨B,hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
    have hp : Good (fun z => φ z.2) :=
      ⟨hf.1.continuous.measurable.comp measurable_snd,B,fun z => hB _⟩
    filter_upwards [he,w.noise_block hs ht hf] with ω hw hn
    obtain ⟨_,_,ha,ea⟩ := hw.2 s
    obtain ⟨_,_,hb,eb⟩ := hw.2 t
    have hsub := hb.mono_set (Ioc_subset_Ioc_left (show 0 ≤ (s : ℝ) from s.val_nonneg))
    refine ⟨hsub, ?_⟩
    have hu : Ioc (0:ℝ) s ∪ Ioc (s:ℝ) t = Ioc 0 (t:ℝ) := Ioc_union_Ioc_eq_Ioc s.val_nonneg (NNReal.coe_le_coe.mpr hs)
    have hi := setIntegral_union (s := Ioc (0 : ℝ) s) (t := Ioc (s : ℝ) t)
      (disjoint_left.mpr (fun _ hx hy => not_lt_of_ge hx.2 hy.1))
      measurableSet_Ioc ha hsub
    rw [hu] at hi
    rw [eb, ea, hi, hn, Pi.sub_apply]
    simp only [WhiteInput.noise,dite_eq_left hp]
    ring
  · intro f hf
    refine ⟨predictable_integrand hpredict 1 hf.1,w.testLocal hf,ae_of_all _ fun ω => ?_⟩
    simp only [WhiteInput.noise,dite_eq_left hf]

end Unified.Couple
end
end

section
open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
open Stable Shift Unified.Conv
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {b : ℝ → ℝ → ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {a : Index} {D : MarkedPRM a P F}

theorem WeakCutWhite.conv_clock (h : WeakCutWhite W b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, Tail.clock 2 0 T (integrand T 1 (amp b u)) ω ≠ ∞ := by
  filter_upwards [h.global_clock hb hn] with ω hw
  exact integrand_clock (amp_pred hb h.paths.predictable) (by norm_num) (hw T).ne

end Unified.Couple
end
end

namespace Unified.Mild
open Paths Gaussian MeasureTheory Set Filter
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X : Process Ω} {u : Paths.Field Ω} {α : ℝ} {μ : FiniteMeasure ℝ}

theorem weak_cut_current_density (h : WeakData P F α μ X u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T),
      (X s.toNNReal ω : Measure ℝ) = densityMeasure (u s.toNNReal ω) := by
  filter_upwards [h.cadlag, Measure.ae_ae_of_ae_prod h.leftDensity] with ω hy hu
  filter_upwards [ae_restrict_of_ae (current_eq_left hy),
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hu] with s he hs
  exact (congrArg FiniteMeasure.toMeasure he).trans hs

theorem weak_cut_current_pair (h : WeakData P F α μ X u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T), ∀ f : ℝ → ℝ,
      Gaussian.pair (X s.toNNReal ω) f = ∫ x, f x * (u s.toNNReal ω x : ℝ) := by
  filter_upwards [weak_cut_current_density h T] with ω hω
  filter_upwards [hω] with s hs
  intro f
  have hu : Measurable (u s.toNNReal ω) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := h.predictable
    exact hm.comp ((measurable_const (a := (s.toNNReal,ω))).prodMk measurable_id)
  unfold Gaussian.pair
  rw [hs,densityMeasure,integral_withDensity_eq_integral_smul hu]
  simp only [NNReal.smul_def,smul_eq_mul,mul_comm]


end Unified.Mild
