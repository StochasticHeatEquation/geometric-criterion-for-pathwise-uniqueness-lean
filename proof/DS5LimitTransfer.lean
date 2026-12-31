import Unified.DotTakeover.DS5Shared
import DS5Coordinates

/-! Composition of finite-scale edit estimates, genuine driver edits and
    weak convergence with detection and same-noise separation in any universe. -/
noncomputable section
universe w
open MeasureTheory Set Real Filter Topology Dot03Separation
open scoped NNReal ENNReal BoundedContinuousFunction
open Unified Unified.Couple Unified.Stable SheTheorem
namespace DS5.Detection
set_option maxHeartbeats 800000
variable {Δ : Type*} [mΔ : MeasurableSpace Δ] {Q : Measure Δ} [IsProbabilityMeasure Q]
  {F : Filtration ℝ≥0 mΔ} [F.IsComplete Q] [F.IsRightContinuous]
  {a : Index} {W : WhiteNoise Q F} {D : MarkedPRM a Q F}
  {γ : ℝ} {μ : FiniteMeasure ℝ} {Z : Paths.Process Δ} {u : Paths.Field Δ}
  {c d L b M : ℝ}
  {ι : Type*} {l : Filter ι} [l.NeBot]
  {Ω : ι → Type*} [mm : ∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {V : ∀ n, Ω n → ℝ} {N : ι → ℕ} {δ : ι → ℝ}
  (E : ∀ n, Fin (N n) → Edit (P n) (V n) d L) {G : ∀ n, Filtration ℝ≥0 (mm n)}

theorem white_from_edits (h : Gaussian.Solution W γ μ Z u)
    (Wn : ∀ n, WhiteNoise (P n) (G n))
    (hz : Tendsto δ l (𝓝 0)) (B : ∀ n, Fin (N n) → Set (ℝ × ℝ))
    (hf : ∀ n i, volume (B n i) ≠ ∞) (hp : ∀ n i, 0 < volume.real (B n i))
    (hb : ∀ n i, Real.sqrt (volume.real (B n i)) ≤ δ n)
    (shift : ∀ n i j, ∀ᵐ x ∂(P n).restrict (E n i).C, x ∈ (E n i).plus →
      whiteCode (Wn n) ((E n i).T x) j = whiteCode (Wn n) x j +
        volume.real ((whiteRect j).carrier ∩ B n i) / Real.sqrt (volume.real (B n i)))
    (hc : 0 < c) (hd : 0 < d) (hl : 0 ≤ L)
    (mv : ∀ n, Measurable (V n)) (pv : ∀ n, ∀ᵐ x ∂P n, 0 ≤ V n x)
    (iv : ∀ n, Integrable (V n) (P n)) (hm : ∀ n, (∫ x, V n x ∂P n) ≤ M)
    (ip : ∀ n, MemLp (Wp (E n)) 2 (P n)) (im : ∀ n, MemLp (Wm (E n)) 2 (P n))
    (bp : ∀ n, lpNorm (Wp (E n)) 2 (P n) ≤ b) (bm : ∀ n, lpNorm (Wm (E n)) 2 (P n) ≤ b)
    (lo : ∀ n, c ≤ ∫ x, Wp (E n) x ∂P n)
    (joint : ∀ f : (ℝ × (WhiteIndex → ℝ)) →ᵇ ℝ,
      Tendsto (fun n => ∫ x, f (V n x,whiteCode (Wn n) x) ∂P n) l
        (𝓝 (∫ x, f (massTwo Z x,whiteCode W x) ∂Q))) :
    detected Q (whiteInput W) Z ∧
      WhiteSeparation.{w} γ μ ∧ ¬ Gaussian.PathwiseUnique.{w} γ μ := by
  apply white_shared h
  exact gap_of_joint_limit E (fun n => whiteCode (Wn n)) hc hd hl mv pv iv hm ip im bp bm lo
    (fun n => measurable_whiteCode (Wn n)) (from_white_shift E Wn hz B hf hp hb shift) joint

theorem jump_from_edits (h : LocalSolution D γ μ Z u)
    (Dn : ∀ n, MarkedPRM a (P n) (G n))
    (hz : Tendsto δ l (𝓝 0))
    (he : ∀ n i, ∀ᵐ x ∂(P n).restrict (E n i).C, x ∈ (E n i).plus →
      ∃ p p' : Point, p.2.2 ≤ δ n ∧ p'.2.2 ≤ δ n ∧
        (Dn n).N ((E n i).T x) + Measure.dirac p = (Dn n).N x + Measure.dirac p')
    (hc : 0 < c) (hd : 0 < d) (hl : 0 ≤ L)
    (mv : ∀ n, Measurable (V n)) (pv : ∀ n, ∀ᵐ x ∂P n, 0 ≤ V n x)
    (iv : ∀ n, Integrable (V n) (P n)) (hm : ∀ n, (∫ x, V n x ∂P n) ≤ M)
    (ip : ∀ n, MemLp (Wp (E n)) 2 (P n)) (im : ∀ n, MemLp (Wm (E n)) 2 (P n))
    (bp : ∀ n, lpNorm (Wp (E n)) 2 (P n) ≤ b) (bm : ∀ n, lpNorm (Wm (E n)) 2 (P n) ≤ b)
    (lo : ∀ n, c ≤ ∫ x, Wp (E n) x ∂P n)
    (joint : ∀ f : (ℝ × (JumpIndex → ℝ)) →ᵇ ℝ,
      Tendsto (fun n => ∫ x, f (V n x,jumpCode (Dn n) x) ∂P n) l
        (𝓝 (∫ x, f (massTwo Z x,jumpCode D x) ∂Q))) :
    detected Q (augment Q (allCounts D)) Z ∧
      JumpSeparation.{w} a γ μ ∧ ¬ JumpPathwiseUnique.{w} a γ μ := by
  apply jump_shared h
  exact gap_of_joint_limit E (fun n => jumpCode (Dn n)) hc hd hl mv pv iv hm ip im bp bm lo
    (fun n => measurable_jumpCode (Dn n)) (from_single_mark E Dn hz he) joint

#print axioms white_from_edits
#print axioms jump_from_edits
end DS5.Detection
