import Unified.Theory09.Coefficient
import Unified.Theory09.Raw
import Unified.Theory09.Pairing

open MeasureTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} {u : Paths.Field Ω} {X : Paths.Process Ω}
    {α : ℝ} {μ : FiniteMeasure ℝ} {a j h : ℝ} {n : ℕ}
    [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]

theorem shape_coefficients (H : Paths.PathData P F α μ X u)
    (ha : 0 < a) (hh : a ≤ h) (j k x : ℝ) (hn : 0 < n) (T t : ℝ≥0) :
    let ν := stopped P (shapeStop X u a j n T t)
    let w := weight h k x
    (∀ᵐ p ∂ν, 0 < weightedMass u w p) ∧
    ∃ L : ℝ, ∀ᵐ p ∂ν.prod volume, fraction u w p ∈ Icc 0 L := by
  obtain ⟨d,B,hd,_,hw⟩ := stopped_window H ha hh j |x| k hn T t
  constructor
  · filter_upwards [hw] with p hp
    exact hd.trans_le (hp h ⟨hh,le_rfl⟩ x le_rfl).1.1
  · refine ⟨B/d,?_⟩
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hw] with p hp
    exact (hp h ⟨hh,le_rfl⟩ x le_rfl).2 p.2

theorem shape_clock (H : Paths.PathData P F α μ X u) (ha : 0 < a)
    (j : ℝ) (n : ℕ) (T t : ℝ≥0) :
    Integrable (rate u j) ((stopped P (shapeStop X u a j n T t)).prod volume) :=
  stopped_rate_integrable H.predictable (shapeStop_time H ha j n T t) (n := n)
    (fun _ => (min_le_right ..).trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_left ..))))

/-- No extra moment, clock or density hypotheses on the path. The remaining
assumptions concern only the test increment at a physical mark. -/
theorem shape_raw_split (ι : Stable.Index) (H : Paths.PathData P F ι.val μ X u)
    (ha : 0 < a) (hh : a ≤ h) (γ k x : ℝ) (hn : 0 < n) (T t : ℝ≥0)
    {M : ℝ} (hm : 0 ≤ M) (J : ((Ω × ℝ) × ℝ) × ℝ → ℝ) :
    let j := ι.val * γ
    let ν := ((stopped P (shapeStop X u a j n T t)).prod volume).prod (Stable.marks ι)
    let r := fun p : ((Ω × ℝ) × ℝ) × ℝ => fraction u (weight h k x) p.1 * p.2
    AEStronglyMeasurable J ν → (∀ᵐ p ∂ν, |J p| ≤ M * r p) →
    IntegrableOn (fun p => rate u j p.1 * J p ^ 2) {p | r p ≤ 1} ν ∧
    IntegrableOn (fun p => rate u j p.1 * |J p|) {p | 1 < r p} ν := by
  intro j ν r hj hb
  obtain ⟨L,hq⟩ := (shape_coefficients H ha hh j k x hn T t).2
  exact raw_split ι hm (shape_clock H ha j n T t) (.of_forall (rate_nonneg u j))
    (fraction_measurable H.predictable (weight_measurable (ha.trans_le hh) k x)) hq hj hb

theorem shape_cusp_limit (H : Paths.PathData P F α μ X u)
    (ha : 0 < a) (hh : a ≤ h) (γ k x : ℝ) (hn : 0 < n) (T t : ℝ≥0)
    {c : ℝ} (hc : 0 < c) {φ : ℝ → ℝ} (hφ : Continuous φ) (hk : HasCompactSupport φ)
    (hnn : ∀ r, 0 ≤ φ r) (hi : (∫ r, φ r) = 1) (l : ℝ) :
    let ν := stopped P (shapeStop X u a (α*γ) n T t)
    let w := weight h k x
    let z := weightedMass u w
    let N := fun p => normalized (Real.sqrt (c/h)) x (z p) w (leftField u p)
    Tendsto (fun η => (-2*l) * ∫ p, z p ^ 2 * (∫ r, N p r *
      (∫ s, dilate φ η (r-s)*N p s)) ∂ν)
      (𝓝[>] (0:ℝ)) (𝓝 ((-2*l) * ∫ p, z p ^ 2 * (∫ r, N p r ^ 2) ∂ν)) := by
  have ht := ha.trans_le hh
  have hz := (shape_coefficients H ha hh (α*γ) k x hn T t).1
  have hle : shapeStop X u a (α*γ) n T t ≤ energyStop (rootRate u 2) n :=
    fun _ => (min_le_right ..).trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_right ..)))
  obtain ⟨h2,hclock⟩ := stopped_square (P := P) H.predictable
    (shapeStop_time H ha (α*γ) n T t) hle
  obtain ⟨_,B,_,_,hw⟩ := weight_window ha hh |x| k
  refine unnormalized_cusp_limit hφ hk hnn hi x (a := Real.sqrt (c/h)) (by positivity)
    hz (weight_measurable ht k x) (W := B) ?_ (measurable_leftField H.predictable) h2 hclock l
  intro y
  rw [abs_of_nonneg (weight_nonneg ht _ _ _)]
  exact (hw h ⟨hh,le_rfl⟩ x le_rfl y).2

end Unified.Theory09
