import Unified.Laplace30.RowKernel
open MeasureTheory Filter Set SheTheorem
open Unified.Theory12 Unified.Theory12.DC30
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.MarkedGrid
universe u
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}
    {g : ℝ →ᵇ ℝ} {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    {b : Strong.Fixed a.val} {μ : State} {Z : Paths.Process Ω} {v : Paths.Field Ω}
local instance : BorelSpace State := Theory15.stateBorel

variable {S : Strip} {H : ℝ≥0} {k n : ℕ}

/-- One common finite space-time strip for every resolution. -/
structure Covers (S : Strip) (b : Strong.Fixed a.val) (H : ℝ≥0) : Prop where
  time : S.T = Ioc 0 H
  line : b.A ⊆ S.B
  mesh : ∀ n : ℕ, ∀ y : ℝ, midpoint (n+2) y ∈ b.A → y ∈ S.B

theorem clock_finite (H : ℝ≥0) : clockMeasure (Ioc 0 H) ≠ ∞ := by
  have h (A : Set ℝ≥0) (ha : MeasurableSet A) :
      MeasurableSet (((↑) : ℝ≥0 → ℝ) '' A) := by
    have he : (((↑) : ℝ≥0 → ℝ) '' A) = Ici 0 ∩ Real.toNNReal ⁻¹' A := by
      ext x
      constructor
      · rintro ⟨t,ht,rfl⟩
        exact ⟨t.coe_nonneg,show (t:ℝ).toNNReal ∈ A by simpa using ht⟩
      · intro hx
        exact ⟨x.toNNReal,hx.2,Real.coe_toNNReal _ hx.1⟩
    rw [he]
    exact measurableSet_Ici.inter (ha.preimage measurable_real_toNNReal)
  rw [clockMeasure, Measure.comap_apply _ NNReal.coe_injective h _ measurableSet_Ioc]
  refine ne_top_of_le_ne_top (measure_Ioc_lt_top (a:= (0:ℝ)) (b:=(H:ℝ))).ne
    (measure_mono ?_)
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨NNReal.coe_pos.mpr hs.1,NNReal.coe_le_coe.mpr hs.2⟩

theorem midpoint_gap (n : ℕ) (x : ℝ) : |x - midpoint (n+2) x| ≤ 1 := by
  have hn : 0 < n+2 := Nat.succ_pos _
  have hx := (tile_iff hn x (Theory12.cell (n+2) x)).mpr rfl
  have hi : 1/((n+2:ℕ):ℝ) ≤ 1 :=
    div_le_self zero_le_one (by push_cast; linarith [(Nat.cast_nonneg (α:=ℝ) n)])
  have hj : 0 ≤ 1/((n+2:ℕ):ℝ) := by positivity
  rw [Theory12.tile,mem_Ico,add_div] at hx
  rw [Theory12.midpoint,one_div,inv_mul_eq_div]
  rw [one_div] at hi hj
  rw [one_div] at hx
  exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem covers_exists (b : Strong.Fixed a.val) (H : ℝ≥0) : ∃ S : Strip, Covers S b H := by
  obtain ⟨R,hR⟩ := (b.bounded a.property.2).subset_closedBall 0
  let S : Strip := ⟨Ioc 0 H, Icc (-(R+1)) (R+1), measurableSet_Ioc, measurableSet_Icc,
    clock_finite H, (measure_Icc_lt_top).ne⟩
  have he (x : ℝ) (hx : x ∈ b.A) : |x| ≤ R := by
    simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hR hx
  refine ⟨S,rfl,fun x hx => abs_le.mp ((he x hx).trans (le_add_of_nonneg_right zero_le_one)),?_⟩
  intro n y hy
  apply abs_le.mp
  have h := abs_add_le (midpoint (n+2) y) (y-midpoint (n+2) y)
  rw [add_sub_cancel] at h
  exact h.trans (add_le_add (he _ hy) (midpoint_gap n y))

end Unified.Laplace30.MarkedGrid
