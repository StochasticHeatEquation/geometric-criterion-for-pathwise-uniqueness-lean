import Unified.Local16.GapMeasure
import Unified.Local16.HeatBorel

/-! Subtract finite measures before integrating the nonnegative test. -/
open MeasureTheory ProbabilityTheory Set Filter Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

theorem diffuse_add (t : ℝ) (ρ σ : Measure ℝ) [IsFiniteMeasure ρ] [IsFiniteMeasure σ] :
    diffuse t (ρ + σ) = diffuse t ρ + diffuse t σ := by
  unfold diffuse
  rw [Measure.add_prod,Measure.map_add _ _ (by fun_prop)]

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ} {s T : ℝ≥0}
  [F.IsComplete P] [F.IsRightContinuous]

theorem gap_heat_mean (ha : MeasurableSet A) (hA : Bornology.IsBounded A)
    (hξ : 0 < ξ) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (hu : RootBound a P A ξ γ u) (hv : RootBound a P A ξ γ v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hst : s < T) {B : Set Ω} (hB : MeasurableSet[F s] B)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω in B, ∫⁻ y, f y ∂(gapState X Y T ω : Measure ℝ) ∂P) =
      ∫⁻ ω in B, ∫⁻ y, heatBorel ((T:ℝ)-s) f y ∂(gapState X Y s ω : Measure ℝ) ∂P := by
  let L := P.restrict B
  let G := gapState X Y
  have mx (r) : Measurable (X r) := (hx.paths.adapted r).mono (F.le r) le_rfl
  have my (r) : Measurable (Y r) := (hy.paths.adapted r).mono (F.le r) le_rfl
  have mw (r) : Measurable (G r) :=
    (gap_adapted hx.paths.adapted hy.paths.adapted ho r).mono (F.le r) le_rfl
  have eq (r) : meanMeasure L (X r) = meanMeasure L (G r) + meanMeasure L (Y r) :=
    mean_add_gap (mx r) (my r) (mw r)
      (ae_restrict_of_ae (ho.mono fun _ h => (Measure.sub_add_cancel_of_le (h r)).symm))
  have fy (r) : IsFiniteMeasure (meanMeasure L (Y r)) :=
    mean_finite (my r) ((mass_martingale hA hy hv).integrable r).integrableOn
  have fx : IsFiniteMeasure (meanMeasure L (X s)) :=
    mean_finite (mx s) ((mass_martingale hA hx hu).integrable s).integrableOn
  have : IsFiniteMeasure (meanMeasure L (G s)) := isFiniteMeasure_of_le (meanMeasure L (X s)) (by
    rw [eq s]
    exact Measure.le_add_right le_rfl)
  have hfs := fy s
  have hfT := fy T
  have he := heat_measure ha hA hξ hγ hg hx hu hst hB
  have he' : meanMeasure L (Y T) = diffuse ((T:ℝ)-s) (meanMeasure L (Y s)) :=
    heat_measure ha hA hξ hγ hg hy hv hst hB
  rw [eq T,eq s,diffuse_add,← he'] at he
  have hk := congrArg (fun ρ => ρ - meanMeasure L (Y T)) he
  simp only [Measure.add_sub_cancel] at hk
  rw [← mean_lintegral (mw T) hf,hk,diffuse_lintegral _ _ hf]
  exact mean_lintegral (mw s) (heatBorel_meas _ hf)

end Unified.Local16
