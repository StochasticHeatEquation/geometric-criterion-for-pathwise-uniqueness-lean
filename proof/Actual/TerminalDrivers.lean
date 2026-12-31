import Actual.TerminalTransfer
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Slice
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open PathSpace Driven
open scoped CompactlySupported
variable {t : ℝ≥0} {b : Scheme a}
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] [IsProbabilityMeasure P]
attribute [local instance] measure_borel measure_countable
variable {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)]
    [∀ n, (Fn n).IsRightContinuous] [F.IsComplete P] [F.IsRightContinuous]
    {j : ℕ → ℕ} {H : ℝ≥0 → Test → Ω → ℝ} {X : Paths.Process Ω}

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem extra_rep (h : represents P read (path v) v) (Y : Ω → ArrayR) :
    represents P (fun p : Track => read p.1) (fun ω => (path v ω,Y ω)) v := h

variable (D : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (μ : FiniteMeasure ℝ)
    (hp : ∀ n, 0 < j n) (hj : Tendsto j atTop atTop)

include hj in
theorem gaussian_transfer (W : WhiteNoise P F)
    (b : Scheme 2) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hx : Paths.WeakData P F 2 μ X v) (hl : LocalField P v)
    (law : TendstoInDistribution
      (fun n => pairAt (D n) (atomic δ (hp n)) μ b (hp n) (white_range hg hg'))
      atTop (fun ω => (path v ω,white W ω)) Pn P) (ht : 0 < t) :
    TendstoInDistribution (fun n ω =>
      (pairAt (D n) (atomic δ (hp n)) μ b (hp n) (white_range hg hg') ω,
        observation (D n) (atomic δ (hp n)) μ b (hp n) (white_range hg hg') t ω))
      atTop (fun ω => ((path v ω,white W ω),X t ω)) Pn P := by
  have h : Admissible 2 γ := ⟨by norm_num,le_rfl,hg,hg'⟩
  let r := white_range hg hg'
  let L := fun n => atomic δ (hp n)
  obtain ⟨hw,hr⟩ := gaussian_from_joint W D μ hp hj b hg hg' hx.predictable hl law
  refine terminal_transfer D L μ b hp r (white W) h hj hx hl hr (white_tests hw) law ?_ ht
  intro Y U hmore
  let := TopologicalSpace.metrizableSpaceMetric Track
  exact gaussian_approx (u:=fun n => stage (D n) (L n) μ b (hp n) r) (v:=v)
    (Xn:=fun n ω => (path (stage (D n) (L n) μ b (hp n) r) ω,Y n ω))
    (Z:=fun ω => (path v ω,U ω)) hp hj b h extra_coords
    (fun n => extra_rep (stage_rep (D n) (L n) μ b (hp n) r) (Y n))
    (fun n => stage_pred (D n) (L n) μ b (hp n) r) D
    (fun n => raw_record (D n) (L n))
    (extra_rep (limit_rep hx.predictable hl) U) hx.predictable (white_record W) hw hmore

include hj in
theorem stable_transfer (B : MarkedPRM δ P F)
    (b : Scheme δ.val) (hg : 1/δ.val ≤ γ) (hg' : γ < 1)
    (hx : Paths.WeakData P F δ.val μ X v) (hl : LocalField P v)
    (law : TendstoInDistribution
      (fun n => pairAt (D n) (truncated δ (hp n)) μ b (hp n) (stable_range δ hg hg'))
      atTop (fun ω => (path v ω,stable B ω)) Pn P) (ht : 0 < t) :
    TendstoInDistribution (fun n ω =>
      (pairAt (D n) (truncated δ (hp n)) μ b (hp n) (stable_range δ hg hg') ω,
        observation (D n) (truncated δ (hp n)) μ b (hp n) (stable_range δ hg hg') t ω))
      atTop (fun ω => ((path v ω,stable B ω),X t ω)) Pn P := by
  have h : Admissible δ.val γ := ⟨δ.property.1,δ.property.2.le,hg,hg'⟩
  let r := stable_range δ hg hg'
  let L := fun n => truncated δ (hp n)
  obtain ⟨H,hi,hr⟩ := stable_from_joint B D μ hp hj b hg hg' hx.predictable hl law
  have hs : Tests P H := stable_tests
    (limit_inputs b δ.property.1 δ.property.2.le hg hg' hx.predictable hl) (fun g t => H t g) hi
  refine terminal_transfer D L μ b hp r (stable B) h hj hx hl hr hs law ?_ ht
  intro Y U hmore
  let := TopologicalSpace.metrizableSpaceMetric Track
  exact stable_approx (u:=fun n => stage (D n) (L n) μ b (hp n) r) (v:=v)
    (X:=fun n ω => (path (stage (D n) (L n) μ b (hp n) r) ω,Y n ω))
    (Z:=fun ω => (path v ω,U ω)) hp hj b h extra_coords
    (fun n => extra_rep (stage_rep (D n) (L n) μ b (hp n) r) (Y n))
    (fun n => stage_pred (D n) (L n) μ b (hp n) r) D
    (fun n => raw_record (D n) (L n))
    (extra_rep (limit_rep hx.predictable hl) U) hx.predictable (stable_record B)
    (fun g hg => ⟨(hi g hg).1,(hi g hg).2.1⟩) hmore

end SHEClosed.Actual.Slice
