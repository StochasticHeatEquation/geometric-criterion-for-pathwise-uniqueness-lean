import Unified.DotTakeover.NG.Cut
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
namespace Unified.NG
open Theory09
open _root_.Theory05.Walsh.Grid

variable {d : ℕ} {f : Fin d → ℝ → ℝ}

theorem dominated {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → ℝ} {V D : Ω → ℝ} (hi : ∀ k, Integrable (U k) P)
    (hd : Integrable D P) (hb : ∀ᵐ p ∂P, ∀ k, ‖U k p‖ ≤ D p)
    (hl : ∀ p, Tendsto (fun k => U k p) atTop (𝓝 (V p))) :
    Integrable V P ∧ Tendsto (fun k => ∫ p, U k p ∂P) atTop (𝓝 (∫ p, V p ∂P)) := by
  have hm := fun k => (hi k).1
  have hlim := Eventually.of_forall (f := ae P) hl
  exact ⟨hd.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hlim)
    (hb.mono fun p hp => le_of_tendsto (hl p).norm (Eventually.of_forall hp)),
    tendsto_integral_of_dominated_convergence _ hm hd (fun k => hb.mono fun _ h => h k) hlim⟩

theorem paired_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : ℕ → Ω → Vec d} {u v : Ω → Vec d} {Z : Ω → ℝ} {A B : ℝ}
    {G : Vec d × Vec d → ℝ} (hg : Continuous G)
    (hi : ∀ k, Integrable (fun p => G (U k p,V k p) * Z p) P) (hz : Integrable Z P)
    (hb : ∀ᵐ p ∂P, ∀ k, ‖U k p‖ ≤ A ∧ ‖V k p‖ ≤ B)
    (hu : ∀ p, Tendsto (fun k => U k p) atTop (𝓝 (u p)))
    (hv : ∀ p, Tendsto (fun k => V k p) atTop (𝓝 (v p))) :
    Integrable (fun p => G (u p,v p) * Z p) P ∧
    Tendsto (fun k => ∫ p, G (U k p,V k p) * Z p ∂P) atTop
      (𝓝 (∫ p, G (u p,v p) * Z p ∂P)) := by
  obtain ⟨D,hd⟩ := ((isCompact_closedBall (0 : Vec d) A).prod
    (isCompact_closedBall (0 : Vec d) B)).exists_bound_of_continuousOn hg.continuousOn
  refine dominated hi (hz.norm.const_mul D) ?_ (fun p =>
    ((hg.tendsto _).comp ((hu p).prodMk_nhds (hv p))).mul tendsto_const_nhds)
  filter_upwards [hb] with p h k
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hd _ (by simpa using h k)) (norm_nonneg _)

theorem bounded_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {U V : ℕ → Ω → Vec d} {u v : Ω → Vec d} {A B : ℝ}
    {G : Vec d × Vec d → ℝ} (hg : Continuous G)
    (hi : ∀ k, Integrable (fun p => G (U k p,V k p)) P)
    (hb : ∀ᵐ p ∂P, ∀ k, ‖U k p‖ ≤ A ∧ ‖V k p‖ ≤ B)
    (hu : ∀ p, Tendsto (fun k => U k p) atTop (𝓝 (u p)))
    (hv : ∀ p, Tendsto (fun k => V k p) atTop (𝓝 (v p))) :
    Integrable (fun p => G (u p,v p)) P ∧
    Tendsto (fun k => ∫ p, G (U k p,V k p) ∂P) atTop (𝓝 (∫ p, G (u p,v p) ∂P)) := by
  simpa only [mul_one] using paired_limit hg
    (fun k => (hi k).mul_const 1) (integrable_const 1) hb hu hv

def truncs (f : Fin d → ℝ → ℝ) (n : ℕ) (i : Fin d) := truncTest (f i) n

def heatVector (f : Fin d → ℝ → ℝ) (μ : FiniteMeasure ℝ) : Vec d :=
  fun i => 1/2 * Gaussian.pair μ (deriv (deriv (f i)))

def atomVector (f : Fin d → ℝ → ℝ) (y : ℝ) : Vec d := fun i => f i y

theorem trunc_bounds (hf : ∀ i, Test (f i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k,
    (∀ μ : FiniteMeasure ℝ, ‖origin μ (truncs f k)‖ ≤ C*μ.mass ∧
      ‖heatVector (truncs f k) μ‖ ≤ C*μ.mass) ∧ ∀ y, ‖atomVector (truncs f k) y‖ ≤ C := by
  choose A ha hb using fun i => (hf i).bound
  let C := ∑ i, A i
  have hc : 0 ≤ C := Finset.sum_nonneg fun i _ => ha i
  have hm (i) : A i ≤ C := Finset.single_le_sum (f := A) (fun j _ => ha j) (Finset.mem_univ i)
  refine ⟨C,hc,fun k => ⟨fun μ => ?_,fun y => (pi_norm_le_iff_of_nonneg hc).mpr
    fun i => ((hb i k y).1.trans (hm i))⟩⟩
  have h : 0 ≤ C * μ.mass := by positivity
  constructor
  · exact (pi_norm_le_iff_of_nonneg h).mpr fun i =>
      Clock.pairing_bound (g := truncs f k i) (fun y => (hb i k y).1.trans (hm i)) μ
  apply (pi_norm_le_iff_of_nonneg h).mpr
  intro i
  unfold heatVector
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (1/2:ℝ) ≤ 1)).trans
    (Clock.pairing_bound (g := deriv (deriv (truncs f k i))) (fun y =>
      (hb i k y).2.2.trans (hm i)) μ)

theorem trunc_origin (hf : ∀ i, Test (f i)) (μ : FiniteMeasure ℝ) :
    Tendsto (fun k => origin μ (truncs f k)) atTop (𝓝 (origin μ f)) :=
  tendsto_pi_nhds.mpr fun i => ((hf i).integrals μ).1

theorem trunc_heat (hf : ∀ i, Test (f i)) (μ : FiniteMeasure ℝ) :
    Tendsto (fun k => heatVector (truncs f k) μ) atTop (𝓝 (heatVector f μ)) :=
  tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.mul ((hf i).integrals μ).2

theorem trunc_atom (f : Fin d → ℝ → ℝ) (y : ℝ) :
    Tendsto (fun k => atomVector (truncs f k) y) atTop (𝓝 (atomVector f y)) :=
  tendsto_pi_nhds.mpr fun i => (trunc_converges (f i) y).1

end Unified.NG
