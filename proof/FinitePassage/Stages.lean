import FinitePassage.SelectedAverage

open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace CompactlySupported
set_option maxHeartbeats 600000
noncomputable section
namespace SHEClosed.Actual.Passage
open SheTheorem Stable Limit Driven PathSpace Slice

open PathSpace.Group08 Group17.StableArray
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} {F : Filtration ℝ≥0 m} [F.IsComplete P]
    [F.IsRightContinuous] {v : Paths.Field Ω} {α δ : Index} {a γ : ℝ} {k : ℕ → ℕ}
    {Z : Ω → Space} {X : ∀ n, Ωn n → Space} {u : ∀ n, Paths.Field (Ωn n)}
    {H : ℝ≥0 → Test → Ω → ℝ} {μ : FiniteMeasure ℝ}

variable [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]

theorem gaussian_stage_average (W : WhiteNoise P F)
    (B : ∀ n, MarkedPRM δ (Pn n) (Fn n))
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme 2) (hg : 1 / (2:ℝ) ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (law : TendstoInDistribution (fun n ω => (path (stage (B n) (atomic δ (hp n)) μ b (hp n) (white_range hg hg')) ω,finiteSheet (B n) (atomic δ (hp n)) ω))
      atTop (fun ω => (Z ω,whiteSheet W ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v), Identity P μ v hw.noise := by
  let L := fun n => atomic δ (hp n)
  let r := white_range hg hg'
  exact gaussian_selected_average W B hp hk b hg hg'
    (fun n => stage_pred (B n) (L n) μ b (hp n) r)
    (fun n => stage_rep (B n) (L n) μ b (hp n) r)
    (Or.inl (fun n => stage_mild (B n) (L n) μ b (hp n) r)) hv hz law

theorem stable_stage_average (D : MarkedPRM α P F)
    (B : ∀ n, MarkedPRM α (Pn n) (Fn n)) (C : ∀ n, Ωn n → Counts)
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme α.val) (hg : 1 / α.val ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (law : TendstoInDistribution (fun n ω => (path (stage (B n) (truncated α (hp n)) μ b (hp n) (stable_range α hg hg')) ω,(finiteSheet (B n) (truncated α (hp n)) ω,C n ω)))
      atTop (fun ω => (Z ω,fullArray D .all ω)) Pn P) :
    ∃ H : ℝ≥0 → Test → Ω → ℝ,
      (∀ g, Good g → Compensated D (timeMarkField 1 (amplitude b γ v) g)
        (fun t => H t g) ∧ Adapted F (fun t => H t g) ∧ ∀ ω, IsCadlag fun t => H t g ω) ∧ Identity P μ v H := by
  let L := fun n => truncated α (hp n)
  let r := stable_range α hg hg'
  exact stable_selected_average D B C hp hk b hg hg'
    (fun n => stage_pred (B n) (L n) μ b (hp n) r)
    (fun n => stage_rep (B n) (L n) μ b (hp n) r)
    (Or.inl (fun n => stage_mild (B n) (L n) μ b (hp n) r)) hv hz law

end SHEClosed.Actual.Passage

#check @SHEClosed.Actual.Passage.gaussian_stage_average
#print axioms SHEClosed.Actual.Passage.gaussian_stage_average
#check @SHEClosed.Actual.Passage.stable_stage_average
#print axioms SHEClosed.Actual.Passage.stable_stage_average
