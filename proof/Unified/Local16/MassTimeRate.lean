import Unified.Local16.MassTimeRegular

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Gaussian Unified.Local16.WeakTime Unified.BridgeScale Unified.Tail
variable {φ ψ : Mild.Family} {B : ℝ} {f : Mild.Test}

open SheTheorem
variable {d b L : ℝ} {g : ℝ → ℝ}

variable {S : Set ℝ} {R q m₀ : ℝ}

variable {H : Ω → ℝ≥0 → ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ}

def massTimeRate (c : Control a) (d : ℝ) (s : ℝ) (v : ℝ → ℝ≥0) (x : ℝ) :=
  1/2 * Mild.spaceDeriv (c.massBack d) s x + c.massBackDt d s x +
    c.massBack d s x * (c.tiltValue v x / c.δ)

theorem massTimeRate_nonpos (c : Control a) (d : ℝ) (s : ℝ) (v : ℝ → ℝ≥0) (x : ℝ) :
    c.massTimeRate d s v x ≤ 0 := by
  have hn : 0 ≤ c.massTime s := (Real.exp_pos _).le
  have hp : 0 ≤ MildKernel.φ (d/2) 0 s x := heatKernel_nonneg _ _
  have ha : c.tiltValue v x ≤ supA c.A := by
    unfold tiltValue
    split
    · exact (le_abs_self _).trans (c.le_supA _)
    · exact c.supA_nonneg
  calc
    _ = ((c.tiltValue v x - supA c.A) * c.massTime s * MildKernel.φ (d/2) 0 s x) / c.δ := by
      rw [massTimeRate,massBackDt,massTimeDt,massBack]
      ring
    _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) hn) hp) c.duration.le

theorem massTimeRate_pair (c : Control a) (hd : 16 ≤ d) (hT : (T:ℝ) < 1)
    (hδ : (T:ℝ) ≤ c.δ) (hu : Paths.PredictableField F.predictable u)
    (ω : Ω) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) T)
    (hp : ∀ k : ℝ → ℝ, pair (X s.toNNReal ω) k = ∫ x, k x * (u s.toNNReal ω x : ℝ)) :
    Integrable (c.massTimeRate d s (u s.toNNReal ω)) (X s.toNNReal ω).toMeasure ∧
    pair (X s.toNNReal ω) (c.massTimeRate d s (u s.toNNReal ω)) =
      c.testedRate X u (c.massBack d) (c.massBackDt d) ω s := by
  let v := u s.toNNReal ω
  let ν := (X s.toNNReal ω).toMeasure
  have hm : Measurable v := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hu' : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu
    exact hu'.comp (measurable_prodMk_left (x := (s.toNNReal,ω)))
  obtain ⟨B,h⟩ := c.massBack_regular hd hT hδ
  have h₁ := Ioc_subset_Icc_self hs
  have hi : Integrable (Mild.spaceDeriv (c.massBack d) s) ν :=
    (integrable_const B).mono' (Mild.section_cont h.lap h₁).aestronglyMeasurable
      (ae_of_all _ fun x => (h.bound s h₁ x).2.2.1)
  have hj : Integrable (c.massBackDt d s) ν :=
    (integrable_const B).mono' (Mild.section_cont h.dt h₁).aestronglyMeasurable
      (ae_of_all _ fun x => (h.bound s h₁ x).2.2.2)
  let k := fun x => c.massBack d s x * (c.tiltValue v x / c.δ)
  have hk : Integrable k ν := by
    have ht : Measurable (c.tiltValue v) := by
      unfold tiltValue
      exact Measurable.ite (measurableSet_le (measurable_coe_nnreal_real.comp hm)
        measurable_const) c.measurable measurable_const
    have hm' : Measurable k := (Mild.section_cont h.value h₁).measurable.mul (ht.div_const _)
    refine (integrable_const (B * (c.K/c.δ))).mono' hm'.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    unfold k
    rw [Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos c.duration]
    exact mul_le_mul (h.bound s h₁ x).1 (div_le_div_of_nonneg_right (c.tiltValue_le v x)
      c.duration.le) (by have := c.duration; positivity) h.pos
  have he : (∫ x, k x ∂ν) = ∫ x, c.spatial u (c.massBack d s) ω s.toNNReal x := by
    change pair (X s.toNNReal ω) k = _
    rw [hp]
    apply integral_congr_ae
    filter_upwards with x
    unfold k tiltValue spatial v
    split <;> ring
  have hh := hi.const_mul (1/2:ℝ)
  refine ⟨(hh.add hj).add hk,?_⟩
  change (∫ x, 1/2 * Mild.spaceDeriv (c.massBack d) s x + c.massBackDt d s x + k x ∂ν) = _
  have hhk := integral_add (hh.add hj) hk
  simp only [Pi.add_apply] at hhk
  rw [hhk,integral_add hh hj,integral_const_mul,he]
  rfl

end Unified.Local16.Control
