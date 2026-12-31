import DotBias6.WhiteEnergyCap
import DotBias6.WhiteTail
import Unified.Theory05.ProductJoint
import Unified.Local16.Relative
import Unified.Theory05.WalshApplication
import Unified.Theory05.GridIto

open Theory05.Walsh Theory05.Levy
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open SheTheorem Unified Unified.Local16 Unified.Couple
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath)
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {W : WhiteNoise P F} {c : Scheme 2} {γ d : ℝ} {s t T : ℝ≥0}

open SHEClosed.Actual
variable {ξ : ℝ} {A : Set ℝ} {hξ : 0 < ξ} {hI : A.OrdConnected}
  {hB : (2:ℝ) < 2 → Bornology.IsBounded A} {hFull : (2:ℝ) = 2 → A = univ}


open Theory05.Walsh.Grid
variable {σ : Ω → WithTop ℝ≥0}

theorem white_log_cut    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0)
    {k : ℝ} (hk : 1 < k) (hσ : IsStoppingTime F σ)
    (hs : σ ≤ whiteCut (ratio X Y d) T k) (n : ℕ)
    (hn : σ ≤ energyStop (whiteShiftField (whiteRelative A ξ γ X Y u v)) n) :
    let Z := ratio X Y d
    let R := whiteRelative A ξ γ X Y u v
    let J := stopField σ (whiteShiftField R)
    ∃ (j : PredictableField F J) (f : LocallySquareIntegrable P J),
      ∀ᵐ ω ∂P, ∀ r ≤ (σ ω).untopA,
        log (Z r ω) = localIntegral W j f r ω - realEnergy J r ω / 2 := by
  intro Z R J
  obtain ⟨p,l,hX⟩ := white_driver_identity hx hy hd he
  obtain ⟨_,hT,hZ,_⟩ := (white_localization hx hy ho hd he T).1 k hk
  obtain ⟨hp,ht⟩ := white_shift_before hx hy ho hd he T hk
  have ht' (ω) : σ ω ≤ ↑T := (hs ω).trans (hT ω)
  have hs' (ω) : (σ ω).untopA ≤ (whiteCut Z T k ω).untopA :=
    WithTop.untopA_mono ((hT ω).trans_lt (WithTop.coe_lt_top T)).ne (hs ω)
  have j : PredictableField F J :=
    (show PredictableField F (whiteShiftField R) from measurable_const.mul hp).stopField hσ
  have f : LocallySquareIntegrable P J := fun r =>
    ae_of_all _ fun ω => ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (stop_energy_cap _ n hn r ω)
  have hk' := one_div_pos.mpr (zero_lt_one.trans hk)
  have hlo : ∀ᵐ ω ∂P, ∀ r ≤ (σ ω).untopA, 1/k ≤ 1 + localIntegral W p l r ω := by
    filter_upwards [hZ,hX] with ω H g r hr
    exact (H _ (hr.trans (hs' ω))).1.trans_eq (g _)
  refine ⟨j,f,?_⟩
  suffices hh : ∀ᵐ ω ∂P, ∀ r ≤ (σ ω).untopA, log (1 + localIntegral W p l r ω) =
      localIntegral W j f r ω - realEnergy J r ω / 2 by
    filter_upwards [hh,hX] with ω H g r hr
    exact (congrArg log (g r)).trans (H r hr)
  refine LogGrid.log_until W p l j f hσ ht' hk' hlo ?_
  filter_upwards [ht,hX,hlo] with ω H g h
  filter_upwards [(H _ (hs' ω)).2,ae_restrict_mem measurableSet_Ioc] with r hr hmem
  have hr' : r.toNNReal ≤ (σ ω).untopA := Real.toNNReal_le_iff_le_coe.mpr hmem.2
  have hrr := (WithTop.coe_le_coe.mpr hr').trans_eq (cap_time_eq (ht' ω))
  have hpos := hk'.trans_le (h _ hr')
  filter_upwards [hr] with y hy
  unfold J stopField
  rw [if_pos ⟨Real.toNNReal_pos.mpr hmem.1,hrr⟩,hy,g]
  unfold whiteShiftField R
  field_simp
  <;> ring

#print axioms white_log_cut
end DotBias6
