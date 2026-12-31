import TriHeatGlue

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Stable SHEUnified.Group19
open scoped Range

variable {Q₀ : Measure (Twice P × Space)} [IsProbabilityMeasure Q₀]
    {V₀ : ℕ → Paths.Field (Twice P)} {φ : ℕ → ℕ}


open scoped BoundedContinuousFunction
variable {Y : ℕ → Ω → Space}
    {f₀ : Paths.Field (Twice P)} {A B : Twice P → ArrayR}

abbrev unitTime := (volume : Measure ℝ).restrict (Ioc 0 1)

theorem layer_eq {g x : Ω → ℝ} {M : ℝ} (hg : Measurable g)
    (hb : ∀ z, g z ∈ Icc 0 1) (hx : Measurable x) (hM : ∀ z, ‖x z‖ ≤ M) :
    Integrable (fun t => ∫ z in {w | t ≤ g w}, x z ∂P) unitTime ∧
    (∫ t, ∫ z in {w | t ≤ g w}, x z ∂P ∂unitTime) = ∫ z, g z * x z ∂P := by
  let H := {p : Ω × ℝ | p.2 ≤ g p.1}
  have hm : MeasurableSet H := measurableSet_le measurable_snd (hg.comp measurable_fst)
  let h := H.indicator (x ∘ Prod.fst)
  have i : Integrable h (P.prod unitTime) :=
    (Integrable.of_bound (hx.comp measurable_fst).aestronglyMeasurable M
      (ae_of_all _ fun p => hM p.1)).indicator hm
  have e₁ : (fun t => ∫ z in {w | t ≤ g w}, x z ∂P) =
      (fun t => ∫ z, h (z,t) ∂P) := by
    funext t
    rw [← integral_indicator (measurableSet_le measurable_const hg)]
    rfl
  rw [e₁]
  refine ⟨i.integral_prod_right,?_⟩
  rw [← integral_prod_symm h i,integral_prod h i]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change (∫ t, (Iic (g z)).indicator (fun _ => x z) t ∂unitTime) = _
  rw [integral_indicator measurableSet_Iic,unitTime,Measure.restrict_restrict measurableSet_Iic,
    inter_comm,Ioc_inter_Iic,min_eq_right (hb z).2,setIntegral_const,
    Real.volume_real_Ioc,sub_zero,max_eq_left (hb z).1,smul_eq_mul]

theorem relative_weight (r : Relative P Y Q) (hY : ∀ i, Measurable (Y i))
    {g : Ω → ℝ} (hg : Measurable g) (hb : ∀ z, g z ∈ Icc 0 1) (f : Space →ᵇ ℝ) :
    Tendsto (fun i => ∫ z, g z * f (Y i z) ∂P) atTop
      (𝓝 (∫ z, g z.1 * f z.2 ∂Q)) := by
  have h₁ (i) := layer_eq (P:=P) hg hb (f.continuous.measurable.comp (hY i))
    (fun z => f.norm_coe_le_norm _)
  have h₂ := layer_eq (P:=Q) (hg.comp measurable_fst) (fun p => hb p.1)
    (f.continuous.measurable.comp measurable_snd) (fun z => f.norm_coe_le_norm _)
  simp only [Function.comp_def] at h₁ h₂
  rw [← h₂.2]
  simp_rw [← fun i => (h₁ i).2]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun i => (h₁ i).1.aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro i
    refine ae_of_all _ fun t => (norm_setIntegral_le_of_norm_le_const (measure_lt_top P _)
      (fun z _ => f.norm_coe_le_norm _)).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _) ((measureReal_mono (subset_univ _)).trans (by simp))
  exact ae_of_all _ fun t => r _ (measurableSet_le measurable_const hg) f

end SHEUnified.TriHeat
end
