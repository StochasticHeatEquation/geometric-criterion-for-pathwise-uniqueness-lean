import Actual.ContinuousProfile
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild Unified.Translation SHEClosed.Joint
  SHEClosed.Conditional SHEClosed.Weighted
open scoped ENNReal NNReal Topology
noncomputable section
namespace SHEClosed.Actual.Regularity
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {T : ℝ≥0} {γ a t q H : ℝ} {α : Stable.Index} {D : Stable.MarkedPRM α P F}
variable [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
theorem upgrade (h : Paths.WeakData P F a μ X u)
    (hs : ∀ T : ℝ≥0, ∀ ht : 0 < T, SpatialVersion P F μ X ht) :
    Paths.PathData P F a μ X u := by
  refine ⟨h.adapted,h.initial,h.cadlag,h.gaussian,h.predictable,h.leftDensity,fun T ht =>
    ⟨fun ω x => continuousProfile μ X ht x ω,?_,(hs T ht).fixed⟩⟩
  have hm : Measurable (Function.uncurry (continuousProfile μ X ht)) :=
    (hs T ht).measurable.mono (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl
  exact fun x => hm.comp (f:=fun ω => (x,ω)) (measurable_const.prodMk measurable_id)

theorem gaussian_paths (h : Gaussian.WeakSolution W γ μ X u) : Paths.PathData P F 2 μ X u :=
  upgrade h.paths (fun _ => gaussian_continuous h)

theorem stable_paths (h : Stable.LocalWeakSolution D γ μ X u) : Paths.PathData P F α.val μ X u :=
  upgrade h.paths (fun _ => stable_continuous h)

theorem gaussian_iff (hμ : μ ≠ 0) :
    Gaussian.Solution W γ μ X u ↔ Gaussian.WeakSolution W γ μ X u :=
  ⟨fun h => h.weakSolution,fun h => ⟨h.admissible,hμ,gaussian_paths h,h.equation⟩⟩

theorem stable_iff (hμ : μ ≠ 0) :
    Stable.LocalSolution D γ μ X u ↔ Stable.LocalWeakSolution D γ μ X u :=
  ⟨fun h => h.weakSolution,fun h => ⟨h.admissible,hμ,stable_paths h,h.equation⟩⟩

open Limit PathSpace
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {Z : Ω → Space} {δ : Stable.Index} {k : ℕ → ℕ}

theorem gaussian_full (W : WhiteNoise P F) (B : ∀ n, Stable.MarkedPRM δ (Pn n) (Fn n))
    (μ : FiniteMeasure ℝ) (hμ : μ ≠ 0) (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (hf : ∀ t, seen Z t ≤ F t)
    (law : TendstoInDistribution
      (fun n => pairAt (B n) (atomic δ (hp n)) μ (.power (α:=2)) (hp n) (white_range hg hg'))
      atTop (fun ω => (Z ω,white W ω)) Pn P) :
    path (display Z) = Z ∧ ∃ Y : Paths.Process Ω, Gaussian.Solution W γ μ Y (display Z) := by
  obtain ⟨he,Y,hY⟩ := gaussian_law W B μ hp hk hg hg' hf law
  exact ⟨he,Y,(gaussian_iff hμ).mpr hY⟩

theorem stable_full (D : Stable.MarkedPRM α P F) (B : ∀ n, Stable.MarkedPRM α (Pn n) (Fn n))
    (μ : FiniteMeasure ℝ) (hμ : μ ≠ 0) (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (hg : 1/α.val ≤ γ) (hg' : γ < 1) (hf : ∀ t, seen Z t ≤ F t)
    (law : TendstoInDistribution
      (fun n => pairAt (B n) (truncated α (hp n)) μ (.power (α:=α.val)) (hp n) (stable_range α hg hg'))
      atTop (fun ω => (Z ω,stable D ω)) Pn P) :
    path (display Z) = Z ∧ ∃ Y : Paths.Process Ω, Stable.LocalSolution D γ μ Y (display Z) := by
  obtain ⟨he,Y,hY⟩ := stable_law D B μ hp hk hg hg' hf law
  exact ⟨he,Y,(stable_iff hμ).mpr hY⟩

end SHEClosed.Actual.Regularity
