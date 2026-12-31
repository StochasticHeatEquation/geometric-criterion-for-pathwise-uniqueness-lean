import Actual.StagePath
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.PathSpace
open Limit
open Driven Stable SheTheorem
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
variable {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {v : Paths.Field Ω}
    {α δ : Index} {a γ : ℝ} {k : ℕ → ℕ}

def pairAt {i : ℕ} (B : MarkedPRM δ P F) (L : Layer δ i)
    (μ : FiniteMeasure ℝ) (b : Scheme a) (hi : 0 < i) (h : γ ∈ Icc (0:ℝ) 1) (ω : Ω) :=
  (path (stage B L μ b hi h) ω,raw B L ω)

theorem white_range (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) : γ ∈ Icc (0:ℝ) 1 :=
  ⟨by linarith,hg'.le⟩

theorem stable_range (α : Index) (hg : 1/α.val ≤ γ) (hg' : γ < 1) : γ ∈ Icc (0:ℝ) 1 :=
  ⟨(one_div_pos.mpr (zero_lt_one.trans α.property.1)).le.trans hg,hg'.le⟩

/-- The law concerns only observed raw rectangles and the constructed finite
fields. It contains neither stochastic integral convergence nor weak tests. -/
theorem gaussian_from_joint (W : WhiteNoise P F)
    (B : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (μ : FiniteMeasure ℝ)
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme 2) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v)
    (law : TendstoInDistribution
      (fun n => pairAt (B n) (atomic δ (hp n)) μ b (hp n) (white_range hg hg'))
      atTop (fun ω => (path v ω,white W ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v), Recovered P F 2 μ v hw.noise := by
  have h := white_range hg hg'
  let L := fun n => atomic δ (hp n)
  exact gaussian_limit hp hk b hg hg' coords
    (fun n => stage_rep (B n) (L n) μ b (hp n) h)
    (fun n => stage_pred (B n) (L n) μ b (hp n) h) B
    (fun n => raw_record (B n) (L n))
    (fun n => stage_weak (B n) (L n) μ b (hp n) h)
    (limit_rep hv hl) hv (white_record W) law

theorem stable_from_joint (D : MarkedPRM α P F)
    (B : ∀ n, MarkedPRM α (Pn n) (Fn n)) (μ : FiniteMeasure ℝ)
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme α.val) (hg : 1/(α.val:ℝ) ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v)
    (law : TendstoInDistribution
      (fun n => pairAt (B n) (truncated α (hp n)) μ b (hp n) (stable_range α hg hg'))
      atTop (fun ω => (path v ω,stable D ω)) Pn P) :
    ∃ H : ℝ≥0 → Test → Ω → ℝ,
      (∀ g, Good g → Compensated D (timeMarkField 1 (amplitude b γ v) g)
        (fun t => H t g) ∧ Adapted F (fun t => H t g) ∧ ∀ ω, IsCadlag fun t => H t g ω) ∧
      Recovered P F α.val μ v H := by
  have h := stable_range α hg hg'
  let L := fun n => truncated α (hp n)
  exact stable_limit hp hk b hg hg' coords
    (fun n => stage_rep (B n) (L n) μ b (hp n) h)
    (fun n => stage_pred (B n) (L n) μ b (hp n) h) B
    (fun n => raw_record (B n) (L n))
    (fun n => stage_weak (B n) (L n) μ b (hp n) h)
    (limit_rep hv hl) hv (stable_record D) law

theorem gaussian_solution (W : WhiteNoise P F)
    (B : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (μ : FiniteMeasure ℝ)
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v)
    (law : TendstoInDistribution
      (fun n => pairAt (B n) (atomic δ (hp n)) μ (.power (α:=2)) (hp n) (white_range hg hg'))
      atTop (fun ω => (path v ω,white W ω)) Pn P) :
    ∃ Y : Paths.Process Ω, Gaussian.WeakSolution W γ μ Y v := by
  obtain ⟨hw,hr⟩ := gaussian_from_joint W B μ hp hk .power hg hg' hv hl law
  obtain ⟨Y,hY,_⟩ := gaussian_power (h:=hw) hg hg' hv hl hr.1
  exact ⟨Y,hY⟩

theorem stable_solution (D : MarkedPRM α P F)
    (B : ∀ n, MarkedPRM α (Pn n) (Fn n)) (μ : FiniteMeasure ℝ)
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (hg : 1/(α.val:ℝ) ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v)
    (law : TendstoInDistribution
      (fun n => pairAt (B n) (truncated α (hp n)) μ (.power (α:=α.val)) (hp n) (stable_range α hg hg'))
      atTop (fun ω => (path v ω,stable D ω)) Pn P) :
    ∃ Y : Paths.Process Ω, LocalWeakSolution D γ μ Y v := by
  obtain ⟨H,hi,hr⟩ := stable_from_joint D B μ hp hk .power hg hg' hv hl law
  obtain ⟨Y,hY,_⟩ := stable_power_solution hg hg' hv hl hi hr.1
  exact ⟨Y,hY⟩

end SHEClosed.Actual.PathSpace
