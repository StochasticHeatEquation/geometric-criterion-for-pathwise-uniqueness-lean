import Actual.TerminalDrivers
import Actual.WeakExistence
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
open Tight Regularity


/-- Triples record the actual field and centered cells as well as the
post-addition measure. The entire sequence is on the original marked
space when δ is the stable parameter. -/
def packet (D : MarkedPRM δ P F) (L : Layer δ k) (μ : FiniteMeasure ℝ)
    (b : Scheme a) (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1) (t : ℝ≥0) (ω : Ω) :
    Track × FiniteMeasure ℝ :=
  (pairAt D L μ b hk hg ω,observation D L μ b hk hg t ω)

def stablePacket (D : MarkedPRM δ P F) (μ : FiniteMeasure ℝ) (hk : 0 < k)
    (hg : 1/δ.val ≤ γ) (hg' : γ < 1) :=
  packet D (truncated δ hk) μ (.power (α:=δ.val)) hk (stable_range δ hg hg')

def gaussianPacket (D : MarkedPRM δ P F) (μ : FiniteMeasure ℝ) (hk : 0 < k)
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) :=
  packet D (atomic δ hk) μ (.power (α:=2)) hk (white_range hg hg')

variable (μ : FiniteMeasure ℝ) (hp : ∀ n, 0 < j n) (hj : Tendsto j atTop atTop)

include hj in
theorem stable_terminal (D : MarkedPRM δ P F)
    (hg : 1/δ.val ≤ γ) (hg' : γ < 1) :
    ∃ (φ : ℕ → ℕ) (Q : Measure (Ω × Tight.State)) (_ : IsProbabilityMeasure Q)
      (B : MarkedPRM δ (extended Q) (joined Q F))
      (Y : Paths.Process (Extension Q)) (u : Paths.Field (Extension Q)),
      StrictMono φ ∧ MeasurePreserving (outcome Q) (extended Q) P ∧
      (∀ s, (F s).comap (outcome Q) ≤ joined Q F s) ∧
      B.N = D.N ∘ outcome Q ∧ (∀ A, B.count A = D.count A ∘ outcome Q) ∧
      LocalWeakSolution B γ μ Y u ∧ Paths.PathData (extended Q) (joined Q F) δ.val μ Y u ∧
      (μ ≠ 0 → LocalSolution B γ μ Y u) ∧
      ∀ t : ℝ≥0, 0 < t → TendstoInDistribution
        (fun n => stablePacket D μ (hp (φ n)) hg hg' t)
        atTop (fun ω => ((path u ω,stable B ω),Y t ω)) (fun _ => P) (extended Q) := by
  obtain ⟨φ,Q,hQ,B,hφ,hq,_,he,hc,law⟩ := stable_joint D μ hp hj .power hg hg'
  have past := added_past Q F
  have hj' := hj.comp hφ.tendsto_atTop
  obtain ⟨hv,hl,hpath⟩ := display_input past law
  obtain ⟨Y,hY⟩ := stable_solution B (fun _ => D) μ (k:=j ∘ φ)
    (fun n => hp (φ n)) hj' hg hg' hv hl (by rw [hpath]; exact law)
  refine ⟨φ,Q,hQ,B,Y,_,hφ,preserves hq,embed_past Q F,he,hc,hY,stable_paths hY,
    fun hm => (stable_iff hm).mpr hY,fun t ht => ?_⟩
  exact stable_transfer (fun _ => D) μ (j:=j ∘ φ) (fun n => hp (φ n)) hj'
    B .power hg hg' hY.paths hl (by rw [hpath]; exact law) ht

include hj in
theorem gaussian_terminal (W : WhiteNoise P F) (D : ∀ n, MarkedPRM δ (Pn n) (Fn n))
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) :
    ∃ (φ : ℕ → ℕ) (Q : Measure (Ω × Tight.State)) (_ : IsProbabilityMeasure Q)
      (V : WhiteNoise (extended Q) (joined Q F))
      (Y : Paths.Process (Extension Q)) (u : Paths.Field (Extension Q)),
      StrictMono φ ∧ MeasurePreserving (outcome Q) (extended Q) P ∧
      (∀ s, (F s).comap (outcome Q) ≤ joined Q F s) ∧
      (∀ A, V.value A = W.value A ∘ outcome Q) ∧
      Gaussian.WeakSolution V γ μ Y u ∧ Paths.PathData (extended Q) (joined Q F) 2 μ Y u ∧
      (μ ≠ 0 → Gaussian.Solution V γ μ Y u) ∧
      ∀ t : ℝ≥0, 0 < t → TendstoInDistribution
        (fun n => gaussianPacket (D (φ n)) μ (hp (φ n)) hg hg' t)
        atTop (fun ω => ((path u ω,white V ω),Y t ω)) (fun n => Pn (φ n)) (extended Q) := by
  obtain ⟨φ,Q,hQ,V,hφ,hq,hf,he,law⟩ := prescribed_joint D μ hp hj .power hg hg' W
  have past := added_past Q F
  have hj' := hj.comp hφ.tendsto_atTop
  obtain ⟨hv,hl,hpath⟩ := display_input past law
  obtain ⟨Y,hY⟩ := gaussian_solution V (fun n => D (φ n)) μ (k:=j ∘ φ)
    (fun n => hp (φ n)) hj' hg hg' hv hl (by rw [hpath]; exact law)
  refine ⟨φ,Q,hQ,V,Y,_,hφ,hq,hf,he,hY,gaussian_paths hY,
    fun hm => (gaussian_iff hm).mpr hY,fun t ht => ?_⟩
  exact gaussian_transfer (fun n => D (φ n)) μ (j:=j ∘ φ) (fun n => hp (φ n)) hj'
    V .power hg hg' hY.paths hl (by rw [hpath]; exact law) ht

end SHEClosed.Actual.Slice
