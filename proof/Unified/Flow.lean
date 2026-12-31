import Unified.Picard
import Unified.FlowContinuity

open MeasureTheory Set SheTheorem Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Absorption.Scheme
variable (p : Scheme)

def correction : Family := fun μ t y => ⨆ k, p.iter k μ t y

def flow : Family := fun μ t y => HeatStart.evolve μ t y - p.correction μ t y

theorem good_limit : p.Good p.correction := by
  constructor
  · exact Measurable.iSup (f := fun k (z : Start × ℝ × ℝ) => p.iter k z.1 z.2.1 z.2.2)
      (fun k => (p.good k).1)
  · intro μ t ht y
    have hb : BddAbove (range fun k => p.iter k μ t y) :=
      ⟨p.M*t, forall_mem_range.mpr (fun k => ((p.good k).2 μ t ht y).2)⟩
    exact ⟨(((p.good 0).2 μ t ht y).1.trans (le_ciSup hb 0)),
      ciSup_le (fun k => ((p.good k).2 μ t ht y).2)⟩

theorem converges (μ : Start) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Tendsto (fun k => p.iter k μ t x) atTop (𝓝 (p.correction μ t x)) :=
  tendsto_atTop_ciSup (p.increasing μ ht x)
    ⟨p.M*t, forall_mem_range.mpr (fun k => ((p.good k).2 μ t ht x).2)⟩

theorem joint : Joint p.flow := by
  have h := p.good_limit.1
  have he := joint_heat
  unfold Joint at *
  exact he.sub h

theorem ordered {μ ν : Start} (hm : μ.toMeasure ≤ ν.toMeasure) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    p.flow μ t x ≤ p.flow ν t x :=
  le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub (p.converges μ ht x))
    (tendsto_const_nhds.sub (p.converges ν ht x)) (fun k => p.comparison k hm ht x)

theorem zero_iter (k : ℕ) : p.iter k 0 = fun _ _ => 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext t y
    simp [iter, damp, smoothed, source, react, ih, HeatStart.evolve, cutoff_zero _ p.radius]

theorem nonneg {t : ℝ} (ht : 0 < t) (x : ℝ) (μ : Start) : 0 ≤ p.flow μ t x := by
  have h := p.ordered (μ := 0) (ν := μ) (by exact bot_le) ht x
  simpa [flow, correction, p.zero_iter, HeatStart.evolve] using h

theorem source_limit (μ : Start) (r : ℝ) (hr : 0 < r) (y : ℝ) :
    Tendsto (fun k => p.source (p.iter k) μ r y) atTop
      (𝓝 (p.source p.correction μ r y)) := by
  have hc : Continuous (fun s => cutoff p.A p.n p.ξ p.γ y (HeatStart.evolve μ r y - s)) := by
    by_cases hy : y ∈ Icc (-p.n) p.n ∩ p.A
    · simp only [cutoff, indicator_of_mem hy]
      exact ((Real.continuous_rpow_const p.power.1).comp
        (by fun_prop : Continuous (fun s => min (max 0 (HeatStart.evolve μ r y - s)) p.n + p.ξ))).sub
          continuous_const
    · simp only [cutoff, indicator_of_notMem hy]
      exact continuous_const
  have hu := p.converges μ hr y
  exact (hu.const_mul p.C).add (((hc.tendsto _).comp hu).const_mul p.c)

theorem fixed (μ : Start) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    p.correction μ t x = damp p.C (p.source p.correction μ) t x := by
  apply tendsto_nhds_unique ((p.converges μ ht x).comp (tendsto_add_atTop_nat 1))
  exact damp_limit p.Cpos.le (fun n => p.source_strip (p.good n) μ)
    (B := p.C*(p.M*t)+p.M) (fun n _ hr => p.source_uniform (p.good n) μ hr)
    (p.source_limit μ) x

theorem correction_strip (μ : Start) : Strip (p.correction μ) := by
  refine ⟨p.good_limit.1.sectionMeas μ, fun T => ⟨p.M*T, fun r hr y => ?_⟩⟩
  have h := p.good_limit.2 μ r hr.1 y
  rw [Real.norm_of_nonneg h.1]
  exact h.2.trans (mul_le_mul_of_nonneg_left hr.2.le p.Mnonneg)

theorem react_strip (μ : Start) : Strip (p.react p.correction μ) := by
  refine ⟨(p.react_joint p.good_limit.1).sectionMeas μ, fun _ =>
    ⟨p.n^p.γ, fun r _ y => ?_⟩⟩
  have h := p.react_bounds p.correction μ r y
  rw [Real.norm_of_nonneg h.1]
  exact h.2

theorem correction_eq (μ : Start) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    p.correction μ t x = p.c * loss (p.react p.correction μ) t x := by
  have e := (p.source_strip p.good_limit μ).duhamel p.Cpos ht x
  have he : loss (damp p.C (p.source p.correction μ)) t x = loss (p.correction μ) t x := by
    unfold loss
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    unfold smoothed
    simp_rw [p.fixed μ hr.1]
  rw [he, ← p.fixed μ ht x] at e
  have h := loss_combo (p.correction_strip μ) (p.react_strip μ) p.C p.c t x
  change loss (p.source p.correction μ) t x = _ at h
  rw [h] at e
  linarith

theorem mild (μ : Start) : Mild μ p.A p.n p.ξ p.γ p.c (p.flow μ) := by
  refine ⟨p.support,p.radius,p.shift,p.power,p.drift,p.joint.sectionMeas μ,
    fun _ ht x => p.nonneg ht x μ, fun t ht x => ?_⟩
  exact congrArg (fun z => HeatStart.evolve μ t x - z) (p.correction_eq μ ht x)

/-- Simultaneous construction of all starting states. The extensions at nonpositive times
are used for measurability only. The trace is tested against every bounded continuous function. -/
theorem absorption_flow :
    ∃ w : Family, Joint w ∧
      (∀ μ : Start, Mild μ p.A p.n p.ξ p.γ p.c (w μ) ∧
        (∀ t, 0 < t → (∫ x, w μ t x) ≤ μ.toMeasure.real univ ∧
          ∀ x, ContinuousAt (Function.uncurry (w μ)) (t,x)) ∧
        ∀ f : ℝ →ᵇ ℝ, Tendsto (fun t => ∫ x, w μ t x * f x) (𝓝[>] 0)
          (𝓝 (∫ x, f x ∂μ.toMeasure))) ∧
      ∀ μ ν : Start, μ.toMeasure ≤ ν.toMeasure → ∀ t, 0 < t → ∀ x, w μ t x ≤ w ν t x :=
  ⟨p.flow, p.joint, fun μ => ⟨p.mild μ, fun _ ht =>
    ⟨(p.mild μ).mass ht, (p.mild μ).continuous ht⟩, (p.mild μ).weak_limit⟩,
    fun _ _ h _ ht => p.ordered h ht⟩

end Unified.Absorption.Scheme

namespace Unified.Absorption.Scheme

/-- Use A = univ and ξ = 1/n for the power option, or a bounded interval and fixed shift. -/
def stable (a : Stable.Index) {A : Set ℝ} {n ξ γ : ℝ} (hA : MeasurableSet A)
    (hn : 0 < n) (hξ : 0 < ξ) (hγ : γ ∈ Icc 0 1) : Scheme :=
  ⟨A,n,ξ,γ,Unified.Absorption.drift (truncated a n),hA,hn.le,hξ,hγ,(truncated_first a hn).2⟩

/-- The atomic approximation of the Gaussian driver, with second moment two. -/
def gaussian {A : Set ℝ} {n ξ γ : ℝ} (hA : MeasurableSet A)
    (hn : 0 < n) (hξ : 0 < ξ) (hγ : γ ∈ Icc 0 1) : Scheme :=
  ⟨A,n,ξ,γ,Unified.Absorption.drift (atoms n),hA,hn.le,hξ,hγ, by rw [(atoms_first hn).2]; positivity⟩

end Unified.Absorption.Scheme
