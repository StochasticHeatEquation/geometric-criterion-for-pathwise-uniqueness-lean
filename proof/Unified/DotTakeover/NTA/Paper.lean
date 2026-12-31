import Unified.DotTakeover.NTA.Normalized

/-! Numerical supremum on the entire plane and the unbundled conclusion
for both the original and the updated measure. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Unified.NTA
open Theory09

def envelope (H : Field2) (p : Plane) : ℝ :=
  max |H p| (max |D false H p| (max |D true H p|
    (max |D false (D false H) p| (max |D false (D true H) p|
      (max |D true (D false H) p| |D true (D true H) p|)))))

def jetNorm (H : Field2) : ℝ := ⨆ p, envelope H p

theorem C2Error.norm_bounds {H : Field2} {d : ℝ} (hb : C2Error d H) :
    0 ≤ jetNorm H ∧ jetNorm H ≤ d := by
  have hm (p) : envelope H p ≤ d :=
    max_le (hb.val p) (max_le (hb.first false p) (max_le (hb.first true p)
      (max_le (hb.second false false p) (max_le (hb.second false true p)
        (max_le (hb.second true false p) (hb.second true true p))))))
  have ht : BddAbove (range (envelope H)) := ⟨d, forall_mem_range.mpr hm⟩
  have hl : 0 ≤ envelope H (0,0) := (abs_nonneg _).trans (le_max_left _ _)
  exact ⟨hl.trans (le_ciSup ht (0,0)), ciSup_le hm⟩

theorem WeightedC2.jetNorm_tendsto {F : Field2} {G : ℕ → Kernel} {w : ℝ → ℝ}
    (hj : WeightedC2 w F G) :
    Tendsto (fun n => jetNorm (weightedError w (G n) F)) atTop (𝓝 0) := by
  obtain ⟨d,hd,hb⟩ := hj
  exact squeeze_zero (fun n => (hb n).norm_bounds.1) (fun n => (hb n).norm_bounds.2) hd

/-- A paper-facing signature with no side assumptions about the approximants,
the measure, the heat tail or a stochastic equation. -/
theorem normalized_tensor_paper {F : ℝ × ℝ → ℝ} {h : ℝ} (hh : 0 < h) (x : ℝ)
    (hf : ContDiff ℝ ∞ F) (hu : ∀ p, |F p| ≤ 1)
    (hb : ∃ B : ℝ, (∀ i p, |D i F p| ≤ B) ∧
      (∀ i j p, |D i (D j F) p| ≤ B)) :
    let w := heat h x
    ∃ G : ℕ → ℝ → ℝ → ℝ, (∀ n, SmoothSum (G n)) ∧ (∀ n u v, |G n u v| ≤ 1) ∧
      Tendsto (fun n => jetNorm (weightedError w (G n) F)) atTop (𝓝 0) ∧
      ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], μ ≠ 0 → ∀ n,
        (0 < ∫ u, w u ∂μ) ∧
        |(∫ p : ℝ × ℝ, w p.1 * w p.2 * G n p.1 p.2 ∂μ.prod μ) /
          (∫ u, w u ∂μ)^2| ≤ 1 ∧
        ∀ b y : ℝ, 0 ≤ b →
          let ν := μ + ENNReal.ofReal b • Measure.dirac y
          (∫ u, w u ∂ν) = (∫ u, w u ∂μ) + b * w y ∧
          (0 < ∫ u, w u ∂ν) ∧
          |(∫ p : ℝ × ℝ, w p.1 * w p.2 * G n p.1 p.2 ∂ν.prod ν) /
            (∫ u, w u ∂ν)^2| ≤ 1 := by
  obtain ⟨G,ha⟩ := normalized_tensor_approximation hh x hf hu hb
  intro w
  refine ⟨G,ha.sums,ha.unit,ha.jets.jetNorm_tendsto,?_⟩
  intro μ _ hμ n
  have hs := ha.original μ hμ n
  refine ⟨hs.positive,hs.bound,?_⟩
  intro b y hby
  obtain ⟨he,hj⟩ := ha.jump μ hμ b y hby n
  exact ⟨he,hj.positive,hj.bound⟩

end Unified.NTA
