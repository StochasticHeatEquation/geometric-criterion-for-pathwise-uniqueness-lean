import Unified.DotTakeover.NG.Positive
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
namespace Unified.NG
open Theory09
open _root_.Theory05.Walsh.Grid

def four (B : ℝ → ℝ) (i : Fin 4) (x : Vec 3) :=
  (![x 0 * B (x 0), B (x 0) * x 1, B (x 0) * x 2 / x 0, ∫ w in 0..x 0, B w] : Vec 4) i

variable {B : ℝ → ℝ}

theorem primitive_smooth (hB : ContDiffOn ℝ 2 B (Ioi 0)) (hm : Measurable B)
    (hi : ∀ z, 0 < z → IntervalIntegrable B volume 0 z) :
    ContDiffOn ℝ 2 (fun z => ∫ w in 0..z, B w) (Ioi 0) := by
  have hd (z) (hz : z ∈ Ioi (0:ℝ)) :
      HasDerivAt (fun r => ∫ w in 0..r, B w) (B z) z :=
    intervalIntegral.integral_hasDerivAt_right (hi z hz)
      hm.stronglyMeasurable.stronglyMeasurableAtFilter
      ((hB.contDiffAt (Ioi_mem_nhds hz)).continuousAt)
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mpr
  exact ⟨fun z hz => (hd z hz).differentiableAt.differentiableWithinAt,
    fun h => by simp at h,(hB.of_le (by decide)).congr (fun z hz => (hd z hz).deriv)⟩

theorem four_smooth (hB : ContDiffOn ℝ 2 B (Ioi 0)) (hm : Measurable B)
    (hi : ∀ z, 0 < z → IntervalIntegrable B volume 0 z) (i : Fin 4) :
    ContDiffOn ℝ 2 (four B i) positiveDomain := by
  have hc (j : Fin 3) : ContDiffOn ℝ 2 (fun x : Vec 3 => x j) positiveDomain :=
    (contDiff_apply ℝ _ _).contDiffOn
  have hf : ContDiffOn ℝ 2 (fun x : Vec 3 => B (x 0)) positiveDomain :=
    hB.comp (hc 0) fun _ h => h
  fin_cases i
  · exact (hc 0).mul hf
  · exact hf.mul (hc 1)
  · exact (hf.mul (hc 2)).div (hc 0) (fun x h => (show 0 < x 0 from h).ne')
  · exact (primitive_smooth hB hm hi).comp (hc 0) fun _ h => h

def profile (c h k x : ℝ) := Theory09.weight h k x * bellAt c h x

def shapeValue (B : ℝ → ℝ) (i : Fin 4) (c h k x : ℝ) (K : ℝ → ℝ → ℝ)
    (ρ : FiniteMeasure ℝ) :=
  four B i (readThree (Theory09.weight h k x) (profile c h k x) (weightedKernel h k x K) ρ)

def shapeHeat (B : ℝ → ℝ) (i : Fin 4) (c h k x : ℝ) (K : ℝ → ℝ → ℝ)
    (ρ : FiniteMeasure ℝ) :=
  let w := Theory09.weight h k x
  let v := profile c h k x
  let U := weightedKernel h k x K
  directional (four B i) (readThree w v U ρ) (heatThree w v U ρ)

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}
    [F.IsRightContinuous] [F.IsComplete P]

theorem gaussian_four (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) {h : ℝ} (hh : a ≤ h) (c k x : ℝ)
    (hB : ContDiffOn ℝ 2 B (Ioi 0)) (hm : Measurable B)
    (hi : ∀ z, 0 < z → IntervalIntegrable B volume 0 z)
    {K : ℝ → ℝ → ℝ} (hk : SmoothSum K) (i : Fin 4) :
    let V := shapeValue B i c h k x K
    Formula P μ X u γ (shapeStop X u a (2*γ) n T t) t V
      (shapeHeat B i c h k x K) (rightSecond V) :=
  shape_stopped_ito S ha hn T t hh k x
    ((Test.heat (ha.trans_le hh) k x).mul (Test.bellAt c h x))
    (weighted_smooth hk h k x) (four_smooth hB hm hi i)

#print axioms gaussian_four
end Unified.NG
