import DriftOccupy

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

open Unified.Stable
variable [F.IsComplete P] [F.IsRightContinuous] {α : Stable.Index} {N : MarkedPRM α P F}
    {I : Finset ℤ} {M : Model I} {x : Ω → State I} {s t T : ℝ≥0}
    {X Y : Ω → Unified.Theory11.Path I} {r : Ω → ℝ≥0} {K : ℝ} {S : Strip} {k : ℕ}

open Unified.Local16 (driver canonical_l1 cost_cover)
variable {b a : State I} {R : ℝ≥0 → Ω → ℝ} {H : Ω → ℝ≥0 → ℝ → ℝ}
    {G : Measure Stable.Point → ℝ} {C : ℝ}

open Unified.Stable.Laplace Unified.BridgeScale
variable {w : Measure Stable.Point × Stable.Point → ℝ}

def gapFlux (M : Model I) (X Y : Ω → Unified.Theory11.Path I) (i : I)
    (ω : Ω) (t : ℝ≥0) := heat M (X ω t) i - heat M (Y ω t) i

def gapBalance (M : Model I) (X Y : Ω → Unified.Theory11.Path I) (i : I)
    (s t : ℝ≥0) (ω : Ω) := (X ω t i - Y ω t i) - (X ω s i - Y ω s i) -
      ∫ u in Ioc s t, gapFlux M X Y i ω u ∂Unified.Theory11.clock

theorem gap_bound (hba : b ≤ a)
    (hx : Forever M N (fun _ => 0) (fun _ => a) X)
    (hy : Forever M N (fun _ => 0) (fun _ => b) Y) (i : I) (s t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ u ≤ t, s ≤ u →
      0 ≤ (X ω s i - Y ω s i) +
        (∫ r in Ioc s t, ‖gapFlux M X Y i ω r‖ ∂Unified.Theory11.clock) +
          gapBalance M X Y i s u ω := by
  filter_upwards [forever_order (isStoppingTime_const F 0) hy hx] with ω hw u hut hsu
  have he (v : ℝ≥0) : IntegrableOn (gapFlux M X Y i ω) (Ioc s v) Unified.Theory11.clock :=
    (heat_int M i ((hx t).paths ω) s v).sub (heat_int M i ((hy t).paths ω) s v)
  have hr := (integral_mono (he u) (he u).norm (fun r => le_abs_self _)).trans
    (setIntegral_mono_set (he t).norm (ae_of_all _ fun _ => norm_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc (le_refl s) hut)))
  unfold gapBalance
  linarith only [hr,(hw hba u bot_le).1 i]

theorem gap_balance_comp {U V : ℝ≥0 → Ω → ℝ} (hba : b ≤ a)
    (hx : Forever M N (fun _ => 0) (fun _ => a) X)
    (hy : Forever M N (fun _ => 0) (fun _ => b) Y)
    {i : I} (hu : Compensated N (whole M i X) U) (hv : Compensated N (whole M i Y) V)
    (s t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ u ∈ Icc s t, gapBalance M X Y i s u ω =
      U u ω - V u ω - (U (min s u) ω - V (min s u) ω) := by
  filter_upwards [heat_between (hx t) i hu,heat_between (hy t) i hv] with ω h g u hu'
  have ht : u ≤ 0 + t := by simpa using hu'.2
  have h₁ := h s u bot_le hu'.1 ht
  have h₂ := g s u bot_le hu'.1 ht
  unfold gapBalance gapFlux
  rw [integral_sub (heat_int M i ((hx t).paths ω) s u) (heat_int M i ((hy t).paths ω) s u),
    min_eq_left hu'.1,h₁,h₂]
  ring

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.gap_bound
#print axioms Unified.Theory12.DC30.gap_bound
#check Unified.Theory12.DC30.gap_balance_comp
#print axioms Unified.Theory12.DC30.gap_balance_comp
