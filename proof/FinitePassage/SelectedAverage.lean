import FinitePassage.FromWindow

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

theorem gaussian_selected_average (W : WhiteNoise P F)
    (B : ∀ n, MarkedPRM δ (Pn n) (Fn n))
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme 2) (hg : 1 / (2:ℝ) ≤ γ) (hg' : γ < 1)
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (eq : FiniteTests Pn μ k (fun n => Driven.observed (B n) (atomic δ (hp n)))
      (fun n => select (atomic δ (hp n)) (intensity δ)) b γ u)
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (law : TendstoInDistribution (fun n ω => (X n ω,finiteSheet (B n) (atomic δ (hp n)) ω))
      atTop (fun ω => (Z ω,whiteSheet W ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v), Identity P μ v hw.noise := by
  have h : Admissible 2 γ := ⟨by norm_num,le_rfl,hg,hg'⟩
  obtain ⟨hw,hl⟩ := DotFinite.gaussian_on_Q W B hp hk b hg hg' hu hx hv hz law
  exact ⟨hw,average_on_Q (Yn:=fun n => finiteSheet (B n) (atomic δ (hp n))) (A:=whiteSheet W)
    (J:=fun n => pre (B n) (atomic δ (hp n)) b γ (u n))
    packWhite_cont hp hk h hu hx (fun n => boxes (B n) _) eq hv hz
    (Or.inl ⟨rfl,W,hw,rfl⟩) (fun _ _ _ => EventuallyEq.rfl) hl⟩

theorem stable_selected_average (D : MarkedPRM α P F)
    (B : ∀ n, MarkedPRM α (Pn n) (Fn n)) (C : ∀ n, Ωn n → Counts)
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme α.val) (hg : 1 / α.val ≤ γ) (hg' : γ < 1)
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (eq : FiniteTests Pn μ k (fun n => Driven.observed (B n) (truncated α (hp n)))
      (fun n => select (truncated α (hp n)) (intensity α)) b γ u)
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (law : TendstoInDistribution (fun n ω => (X n ω,(finiteSheet (B n) (truncated α (hp n)) ω,C n ω)))
      atTop (fun ω => (Z ω,fullArray D .all ω)) Pn P) :
    ∃ H : ℝ≥0 → Test → Ω → ℝ,
      (∀ g, Good g → Compensated D (timeMarkField 1 (amplitude b γ v) g)
        (fun t => H t g) ∧ Adapted F (fun t => H t g) ∧ ∀ ω, IsCadlag fun t => H t g ω) ∧ Identity P μ v H := by
  have h : Admissible α.val γ := ⟨α.property.1,α.property.2.le,hg,hg'⟩
  obtain ⟨H,hi,hl⟩ := DotFinite.stable_on_Q D B C hp hk b hg hg' hu hx hv hz law
  exact ⟨H,hi,average_on_Q
    (Yn:=fun n ω => (finiteSheet (B n) (truncated α (hp n)) ω,C n ω))
    (A:=fullArray D .all) (J:=fun n => pre (B n) (truncated α (hp n)) b γ (u n))
    pack_cont hp hk h hu hx (fun n => boxes (B n) _) eq hv hz
    (Or.inr ⟨α,D,rfl,hi⟩) (fun _ _ _ => EventuallyEq.rfl) hl⟩

end SHEClosed.Actual.Passage

#check @SHEClosed.Actual.Passage.gaussian_selected_average
#print axioms SHEClosed.Actual.Passage.gaussian_selected_average
#check @SHEClosed.Actual.Passage.stable_selected_average
#print axioms SHEClosed.Actual.Passage.stable_selected_average
