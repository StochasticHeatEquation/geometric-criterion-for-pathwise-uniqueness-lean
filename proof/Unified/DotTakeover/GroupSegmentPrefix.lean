import Unified.DotTakeover.GroupSegmentClock

/- One full-measure event, uniform over all finite meshes and indices.
   This part is independent of the one-segment probability bound. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.DotTakeover.Segment
open Unified.Local17.Physical (FM focus moment focus_probe centered moment_meas)
variable {Ω : Type*} {Y : Paths.Process Ω} {k c p K C D s δ x : ℝ} {J i l : ℕ}

open Unified.Local16 Unified.Couple Unified.Stable
open Unified.Local16.ClockRoot (Driver)
open SHEClosed.Conditional (Scheme)
open SHEClosed.Joint (scaling)
variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a γ ξ d : ℝ} {S : Set ℝ}
    {X : Paths.Process Ω} {u y : Paths.Field Ω} {μ ν : FM}
    {R : Ω → ℝ≥0 → ℝ → ℝ}


variable [F.IsComplete P] [F.IsRightContinuous] {Z : Driver P F a}

theorem bias_clock
    (hξ : 0 < ξ) (hS : OrdConnected S)
    (hb : a < 2 → Bornology.IsBounded S) (hf : a = 2 → S = univ)
    (hx : SchemePath Z (.regularized ξ hξ S hS hb hf) γ μ X u)
    (hy : SchemePath Z (.regularized ξ hξ S hS hb hf) γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ) - (ν.mass:ℝ) = d) :
    ∀ᵐ w ∂biased P X Y d,
      Tail.clock a 0 2 (fun t w z => relative S ξ γ X Y u y w t z) w < ∞ ∧
      MonotoneOn (fun t => accrued Z (relative S ξ γ X Y u y) t w) (Iic 2) := by
  have ac : biased P X Y d ≪ P := withDensity_absolutelyContinuous _ _
  have hg := path_range hx
  filter_upwards [bias_left hx hy ho hd he,(upper_energy hx).filter_mono ac.ae_le] with w hw h
  obtain ⟨hc,b,hpos,hl⟩ := hw
  let H := fun t w z => relative S ξ γ X Y u y w t z
  have fin : Tail.clock a 0 2 H w < ∞ :=
    (relative_bound (y:=y) hξ hS hb hf hg.1 hg.2 hc hpos hl).trans_lt
      (ENNReal.div_lt_top h.ne (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hpos _)).ne')
  have mono : Monotone (fun t => Tail.clock a 0 t H w) :=
    fun _ _ e => lintegral_mono_set (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr e))
  refine ⟨fin,?_⟩
  intro s hs t ht e
  dsimp only
  rw [accrued_eq,accrued_eq]
  exact ENNReal.toReal_mono ((mono (show t ≤ 2 from ht)).trans_lt fin).ne (mono e)

omit m in
theorem endpoint_step {w : Ω} {A : ℝ≥0 → Ω → ℝ} (hc : IsCadlag (fun t => Y t w))
    (hi : i ∈ Finset.Ico 1 l) (hd : 0 ≤ Δ A J l w) :
    1+B Y k J i (v J (l-1)) w ≤ (1+B Y k J i (v J l) w) *
      (1 + factor Y A k c K J l w * frac i l ^ c * (1+Δ A J l w)^K) := by
  have hb : v J (l-1) ≤ v J i := v_anti (by have := (Finset.mem_Ico.mp hi).2; omega)
  have hr : v J l ≤ v J (l-1) := v_anti (by omega)
  have hn : |B Y k J i (v J (l-1)) w - B Y k J i (v J l) w| ≤ numerator Y k J l i w :=
    le_csSup (swing_bdd hc hb _) ⟨_,right_mem_Icc.mpr hr,rfl⟩
  have h := (le_abs_self _).trans (hn.trans (swing_le_factor (c:=c) (K:=K) hi hd))
  linarith only [h]

def AllSteps (Y : Paths.Process Ω) (A : ℝ≥0 → Ω → ℝ) (k c K : ℝ) (w : Ω) : Prop :=
  ∀ J l : ℕ, 1 ≤ l → l ≤ J → 0 ≤ Δ A J l w ∧
    ∀ i ∈ Finset.Ico 1 l,
      1+B Y k J i (v J (l-1)) w ≤ (1+B Y k J i (v J l) w) *
        (1 + factor Y A k c K J l w * frac i l ^ c * (1+Δ A J l w)^K)

theorem prefix_steps
    (hξ : 0 < ξ) (hS : OrdConnected S)
    (hb : a < 2 → Bornology.IsBounded S) (hf : a = 2 → S = univ)
    (hx : SchemePath Z (.regularized ξ hξ S hS hb hf) γ μ X u)
    (hy : SchemePath Z (.regularized ξ hξ S hS hb hf) γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ) - (ν.mass:ℝ) = d) (c K : ℝ) :
    ∀ᵐ w ∂biased P X Y d, AllSteps Y (accrued Z (relative S ξ γ X Y u y)) (scaling a γ) c K w := by
  have ac : biased P X Y d ≪ P := withDensity_absolutelyContinuous _ _
  filter_upwards [bias_clock hξ hS hb hf hx hy ho hd he,
    (path_data hy).cadlag.filter_mono ac.ae_le] with w hw h J l hl hj
  have hle (i : ℕ) (hi : i ≤ J) : v J i ∈ Iic (2:ℝ≥0) := by
    apply NNReal.coe_le_coe.mp
    exact (v_le hi).trans (by norm_num)
  have hd' : 0 ≤ Δ (accrued Z (relative S ξ γ X Y u y)) J l w :=
    sub_nonneg.mpr (hw.2 (hle l hj) (hle (l-1) (by omega)) (v_anti (by omega)))
  exact ⟨hd',fun _ hi => endpoint_step h hi hd'⟩

end Unified.DotTakeover.Segment
#print axioms Unified.DotTakeover.Segment.bias_clock
#print axioms Unified.DotTakeover.Segment.prefix_steps
