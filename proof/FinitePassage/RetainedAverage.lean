import FinitePassage.Upper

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

open SHEG14.V8 (Observed)

theorem stable_retained_average (B : MarkedPRM δ P F)
    (N : ∀ n, Ωn n → Measure Point) (C : ∀ n, Ωn n → Counts)
    (prm : ∀ n, Observed ((intensity δ).restrict
      (univ ×ˢ univ ×ˢ Icc (1/(k n:ℝ)) (k n:ℝ))) (Pn n) (Fn n) (N n))
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme δ.val) (hg : 1/δ.val ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (law : TendstoInDistribution (fun n ω =>
      (path (physicalField (N n) (truncated δ (hp n)) μ b (hp n) (stable_range δ hg hg')) ω,
        (originalSheet (N n) (restrictMarks (k n) (intensity δ)) ω,C n ω)))
      atTop (fun ω => (Z ω,fullArray B .all ω)) Pn P) :
    ∃ H : ℝ≥0 → Test → Ω → ℝ,
      (∀ g, Good g → Compensated B (timeMarkField 1 (amplitude b γ v) g)
        (fun t => H t g) ∧ Adapted F (fun t => H t g) ∧ ∀ ω, IsCadlag fun t => H t g ω) ∧
      Identity P μ v H := by
  choose Λ ml R hR G hc hr D π hd he using fun n => (lift_truncated δ (hp n) (prm n)).upper
  have h := law_on_extension law hd
  refine stable_stage_average B D (fun n => C n ∘ π n) hp hk b hg hg' hv hz
    (h.congr (fun n => ?_) EventuallyEq.rfl)
  filter_upwards [he n] with z hz'
  have hs := sheet_on_extension (N:=N n) (x:=π n z) (z:=z) (D n)
    (truncated δ (hp n)) μ b (hp n) (stable_range δ hg hg') hz'
  rw [select_restrict] at hs
  have hf := congrArg Prod.fst hs
  have hg₀ := congrArg Prod.snd hs
  exact Prod.ext hf (Prod.ext hg₀ rfl)

end SHEClosed.Actual.Passage

#check @SHEClosed.Actual.Passage.stable_retained_average
#print axioms SHEClosed.Actual.Passage.stable_retained_average
