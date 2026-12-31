import Actual.WeakChain
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit

open Stable SheTheorem
open scoped CompactlySupported
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {v : Paths.Field Ω}
    {E : Type*} [MeasurableSpace E] [MetricSpace E] [SecondCountableTopology E] [BorelSpace E]
    {read : E → ℝ≥0 → ℝ → ℝ≥0} {X : ∀ n, Ωn n → E} {Z : Ω → E} {idx : Record}
    {Dn : ∀ n, Ωn n → ArrayR} {A : Ω → ArrayR} {k : ℕ → ℕ} {a γ : ℝ}
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {u : ∀ n, Paths.Field (Ωn n)} {δ : Index} {B : ∀ n, MarkedPRM δ (Pn n) (Fn n)}
    {H : ℝ≥0 → Test → Ω → ℝ} {μ : FiniteMeasure ℝ}
variable {α : Index} {D : MarkedPRM α P F} {W : WhiteNoise P F}

/-- Gaussian limit. The stochastic integral and the limiting weak identity
are outputs. Only the pair of field and raw observations converges by hypothesis. -/
theorem gaussian_limit (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme 2) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hr : Coords read) (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (B : ∀ n, MarkedPRM δ (Pn n) (Fn n))
    (hd : ∀ n, Recorded (Pn n) idx (Dn n) (fun ω => select (atomic δ (hp n)) ((B n).N ω))
      (select (atomic δ (hp n)) (intensity δ)))
    (eq : ∀ n, StageEq (Pn n) μ (k n) (fun ω => select (atomic δ (hp n)) ((B n).N ω))
      (select (atomic δ (hp n)) (intensity δ)) b γ (u n))
    (hz : represents P read Z v) (hv : Paths.PredictableField F.predictable v)
    (ha : WhiteRecord W idx A)
    (law : TendstoInDistribution (fun n ω => (X n ω,Dn n ω)) atTop (fun ω => (Z ω,A ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v), Recovered P F 2 μ v hw.noise := by
  have h : Admissible 2 γ := ⟨by norm_num, le_rfl,hg,hg'⟩
  obtain ⟨hw,hi⟩ := realized_white W b hg hg' hv (represented_local hr hz hv)
  exact ⟨hw,recover_limit (fun n => atomic δ (hp n)) hk b h hr hx hu hz hv eq hi
    (gaussian_approx hp hk b h hr hx hu B hd hz hv ha hw law)⟩

/-- Stable limit. The same PRM both records the limiting observations and
drives the recovered equation. -/
theorem stable_limit (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme α.val) (hg : 1/(α.val:ℝ) ≤ γ) (hg' : γ < 1)
    (hr : Coords read) (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (B : ∀ n, MarkedPRM α (Pn n) (Fn n))
    (hd : ∀ n, Recorded (Pn n) idx (Dn n) (fun ω => select (truncated α (hp n)) ((B n).N ω))
      (select (truncated α (hp n)) (intensity α)))
    (eq : ∀ n, StageEq (Pn n) μ (k n) (fun ω => select (truncated α (hp n)) ((B n).N ω))
      (select (truncated α (hp n)) (intensity α)) b γ (u n))
    (hz : represents P read Z v) (hv : Paths.PredictableField F.predictable v)
    (ha : StableRecord D idx A)
    (law : TendstoInDistribution (fun n ω => (X n ω,Dn n ω)) atTop (fun ω => (Z ω,A ω)) Pn P) :
    ∃ H : ℝ≥0 → Test → Ω → ℝ,
      (∀ g, Good g → Compensated D (timeMarkField 1 (amplitude b γ v) g)
        (fun t => H t g) ∧ Adapted F (fun t => H t g) ∧ ∀ ω, IsCadlag fun t => H t g ω) ∧
      Recovered P F α.val μ v H := by
  have h : Admissible α.val γ := ⟨α.property.1,α.property.2.le,hg,hg'⟩
  obtain ⟨I,hi,_⟩ := stable_limit_ramps D b hg hg' hv (represented_local hr hz hv)
  let H := fun t g => I g t
  have hI : Realized P F α.val (amplitude b γ v) H := Or.inr ⟨α,D,rfl,hi⟩
  refine ⟨H,hi,recover_limit (Dn:=Dn) (A:=A) (fun n => truncated α (hp n)) hk b h hr hx hu hz hv eq hI ?_⟩
  exact stable_approx hp hk b h hr hx hu B hd hz hv ha (fun g h' => ⟨(hi g h').1,(hi g h').2.1⟩) law

theorem gaussian_weak (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hr : Coords read) (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (B : ∀ n, MarkedPRM δ (Pn n) (Fn n))
    (hd : ∀ n, Recorded (Pn n) idx (Dn n) (fun ω => select (atomic δ (hp n)) ((B n).N ω))
      (select (atomic δ (hp n)) (intensity δ)))
    (eq : ∀ n, StageEq (Pn n) μ (k n) (fun ω => select (atomic δ (hp n)) ((B n).N ω))
      (select (atomic δ (hp n)) (intensity δ)) (.power (α:=2)) γ (u n))
    (hz : represents P read Z v) (hv : Paths.PredictableField F.predictable v)
    (ha : WhiteRecord W idx A)
    (law : TendstoInDistribution (fun n ω => (X n ω,Dn n ω)) atTop (fun ω => (Z ω,A ω)) Pn P) :
    ∃ Y : Paths.Process Ω, Gaussian.WeakSolution W γ μ Y v := by
  obtain ⟨hw,hy⟩ := gaussian_limit hp hk .power hg hg' hr hx hu B hd eq hz hv ha law
  obtain ⟨Y,hY,_⟩ := gaussian_power (h:=hw) hg hg' hv (represented_local hr hz hv) hy.1
  exact ⟨Y,hY⟩

theorem stable_weak (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (hg : 1/(α.val:ℝ) ≤ γ) (hg' : γ < 1)
    (hr : Coords read) (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (B : ∀ n, MarkedPRM α (Pn n) (Fn n))
    (hd : ∀ n, Recorded (Pn n) idx (Dn n) (fun ω => select (truncated α (hp n)) ((B n).N ω))
      (select (truncated α (hp n)) (intensity α)))
    (eq : ∀ n, StageEq (Pn n) μ (k n) (fun ω => select (truncated α (hp n)) ((B n).N ω))
      (select (truncated α (hp n)) (intensity α)) (.power (α:=α.val)) γ (u n))
    (hz : represents P read Z v) (hv : Paths.PredictableField F.predictable v)
    (ha : StableRecord D idx A)
    (law : TendstoInDistribution (fun n ω => (X n ω,Dn n ω)) atTop (fun ω => (Z ω,A ω)) Pn P) :
    ∃ Y : Paths.Process Ω, LocalWeakSolution D γ μ Y v := by
  obtain ⟨H,hi,hy⟩ := stable_limit hp hk .power hg hg' hr hx hu B hd eq hz hv ha law
  obtain ⟨Y,hY,_⟩ := stable_power_solution hg hg' hv (represented_local hr hz hv) hi hy.1
  exact ⟨Y,hY⟩

end SHEClosed.Actual.Limit
