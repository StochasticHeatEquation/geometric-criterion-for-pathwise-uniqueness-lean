import Actual.WeakExistence
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight.Series
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace Driven
variable {I : Type} [Countable I]

/-- Any countable family of fields and just one compensated array. -/
abbrev Bundle (I : Type) := (I → Space) × ArrayR
def coord (i : I) (z : Bundle I) : State := (z.1 i,z.2)
def past (t : ℝ≥0) (z : Bundle I) (i : I) := before t (coord i z)

omit [Countable I] in
theorem coord_cont (i : I) : Continuous (coord i) :=
  ((continuous_apply i).comp continuous_fst).prodMk continuous_snd

omit [Countable I] in
theorem past_cont (t : ℝ≥0) : Continuous (past (I:=I) t) :=
  continuous_pi fun i => (before_cont t).comp (coord_cont i)

@[instance_reducible] def jointPast (Z : Ω → Bundle I) (t : ℝ≥0) :=
  MeasurableSpace.comap (past t ∘ Z) inferInstance

omit [Countable I] m in
theorem single_le (Z : Ω → Bundle I) (t : ℝ≥0) (i : I) :
    now (coord i ∘ Z) t ≤ jointPast Z t := by
  have hm : Measurable[jointPast Z t] (past t ∘ Z) := Measurable.of_comap_le le_rfl
  exact ((measurable_pi_apply i).comp hm).comap_le

omit [Countable I] m in
theorem past_mono (Z : Ω → Bundle I) : Monotone (jointPast Z) := by
  intro s t h
  apply Measurable.comap_le
  exact @Measurable.of_eval Ω I (fun _ => SeqR × SeqR) (jointPast Z t) _ _ fun i =>
    Measurable.of_comap_le ((now_mono (coord i ∘ Z) h).trans (single_le Z t i))

def pack [IsProbabilityMeasure P] (D : MarkedPRM δ P F) (L : Layer δ k)
    (M : I → FiniteMeasure ℝ) (b : Scheme a) (hp : 0 < k) (h : γ ∈ Icc (0:ℝ) 1) (ω : Ω) : Bundle I :=
  (fun i => (pairAt D L (M i) b hp h ω).1,Limit.raw D L ω)

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {j : ℕ → ℕ} {C : ℝ≥0∞}
    (D : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (L : ∀ n, Layer δ (j n))
    (M : I → FiniteMeasure ℝ) (b : Scheme a) (hp : ∀ n, 0 < j n) (h : Admissible a γ)
local notation "Uₙ" => (fun n => pack (D n) (L n) M b (hp n) h.range)

omit [∀ n, (Fn n).IsRightContinuous] [Countable I] in
theorem pack_meas (n : ℕ) : Measurable (Uₙ n) :=
  (Measurable.of_eval fun i => (pair_meas D L (M i) b hp h n).fst).prodMk (raw_meas _ _)

omit [∀ n, (Fn n).IsRightContinuous] [Countable I] in
theorem pack_past (t : ℝ≥0) (n : ℕ) :
    Measurable[Fn n t] (past t ∘ Uₙ n) :=
  @Measurable.of_eval (Ωn n) I (fun _ => SeqR × SeqR) (Fn n t) _ _ fun i => past_meas (D n) (L n) (M i) b (hp n) h t

theorem pack_tight (hj : ∀ n, 2 ≤ j n) (hc : C ≠ ∞)
    (hs : ∀ n, ScaleBound δ (weight (L n)) a C) :
    TightRV Pn Uₙ := by
  have ht : TightRV Pn (fun n ω => (Uₙ n ω).1) :=
    tight_countable fun i => tight_E D L (M i) b hp h hj hc hs
  exact ht.pair (tight_raw D L h.lower hc hs)

end SHEClosed.Actual.Tight.Series
