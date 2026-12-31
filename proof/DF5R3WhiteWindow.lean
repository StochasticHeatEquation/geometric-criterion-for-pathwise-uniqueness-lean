import DF5R3WhiteEquation
import DF5R3WalshWitness
import MeasureInputs

/-! Only the original SpaceMean and the nonnegative-start linear Walsh
existence and positivity input are required on deterministic windows. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local20.Window.White
set_option maxHeartbeats 1800000

open scoped Unified.Conv
variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {τ : Ω → ℝ≥0} {h : ℝ≥0}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {γ B k x : ℝ} {μ ν : FiniteMeasure ℝ}
    {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}

def PositiveWindows (W : WhiteNoise P F) : Prop :=
  ∀ (s h : ℝ≥0) (hh : 0 < h) (x : ℝ) {ι : Type} [Countable ι] (e : HilbertBasis ι ℝ Hilbert),
    WhitePositive (unitWhite W (τ:=fun _ => s) (isStoppingTime_const F s) hh x) e

private theorem transport {A C : Ω → Field} {M : ℝ≥0 → Ω → Hilbert}
    (eq : A = C) (p : Tail.Pred F (readField C))
    (ha : ∀ᵐ ω ∂P, Tail.clock 2 0 1 (driver A) ω ≠ ∞)
    (hc : ∀ᵐ ω ∂P, Tail.clock 2 0 1 (driver C) ω ≠ ∞)
    (j : Tail.Walsh W e (driver_pred p) hc M) :
    ∃ r : Tail.Pred F (readField A), Tail.Walsh W e (driver_pred r) ha M := by
  subst A
  exact ⟨p,j⟩

theorem stopped (px : Gaussian.Solution W γ μ X u) (py : Gaussian.Solution W γ ν Y v)
    (hτ : Stopped F τ) (hh : 0 < h) (hG : G ≤ hτ.measurableSpace)
    (hB : 0 < B) (hsmall : B ≤ whiteThreshold)
    (ix : Mass P X τ) (iy : Mass P Y τ)
    (iu : FiniteWeighted P 2 (zoom u h k τ x - zoom v h k τ x))
    (pos : WhitePositive (unitWhite W hτ hh x) e) (bal : k*(2-2*γ) = (3-2)/2) :
    witness G hτ.measurableSpace P (zoom u h k τ x - zoom v h k τ x)
      (variationHeat (signed X Y τ h k x)) (rawClock u v 2 γ B k h (fun ω => τ ω) x)
      2 (errorCost (Tail.gaussConst 1)) := by
  have hu := zoom_meas px.paths.predictable h k τ x
  have hv := zoom_meas py.paths.predictable h k τ x
  have pu := zoom_pred hτ hh px.paths.predictable k x
  have pv := zoom_pred hτ hh py.paths.predictable k x
  have nu := zoom_nn u hh k τ x
  have nv := zoom_nn v hh k τ x
  have hg := (one_div_pos.mpr (by norm_num : (0:ℝ)<2)).trans_le px.admissible.1
  obtain ⟨ht,hs,hi⟩ := stopped_data hτ hh k x px.paths py.paths ix iy
  have hb := coeff_bound (P:=P) hu hv nu nv hg px.admissible.2 hB hsmall
  have ir := rem_finite (P:=P) pu pv hu hv nu nv (by norm_num : (1:ℝ)<2) hg px.admissible.2 hB
  obtain ⟨M,p,f,j,hm⟩ := actual_white_equation e px py hτ hh x bal
  have hf := forcing_clock_finite (by norm_num : (1:ℝ)<2) le_rfl
    (threshold_pos 2 (Tail.gaussConst 1)).le hb iu ir
  obtain ⟨q,hq⟩ := transport
    (forcing_eq γ B (zoom u h k τ x) (zoom v h k τ x)) p hf f j
  have hg0 : G ≤ unitF hτ hh 0 := by rw [unit_zero]; exact hG
  rw [← unit_zero hτ hh]
  exact walsh_signed_witness (σ:=signed X Y τ h k x) pos hg0 ht hs hi hb
    (coeff_pred pu pv γ B) (pred_sub pu pv) iu ir q hm hq

theorem physical (px : Gaussian.Solution W γ μ X u) (py : Gaussian.Solution W γ ν Y v)
    (pos : PositiveWindows W) (mx : ∀ T, SpaceMean P u T) (my : ∀ T, SpaceMean P v T)
    {l d : ℝ} (hl : 0 < l) (hd : 0 < d) (x : ℝ) (bal : k*(2-2*γ) = (3-2)/2)
    (hB : 0 < B) (hsmall : B ≤ whiteThreshold) :
    witness (F (l-400*d).toNNReal) (F l.toNNReal) P
      (height u d k (fun _ => l) x - height v d k (fun _ => l) x)
      (variationHeat (startAt (X l.toNNReal) (Y l.toNNReal) d k x))
      (rawClock u v 2 γ B k d (fun _ => l) x) 2 (errorCost (Tail.gaussConst 1)) := by
  obtain ⟨s,hs,⟨e⟩⟩ := Tail.basis_exists Hilbert
  let : Countable s := hs.to_subtype
  let τ := fun _ : Ω => l.toNNReal
  have hτ : Stopped F τ := isStoppingTime_const F l.toNNReal
  have hh := Real.toNNReal_pos.mpr hd
  have hG : F (l-400*d).toNNReal ≤ hτ.measurableSpace := by
    have he : hτ.measurableSpace = F l.toNNReal :=
      IsStoppingTime.measurableSpace_const F l.toNNReal
    rw [he]
    exact F.mono (Real.toNNReal_mono (sub_le_self _ (by positivity)))
  have ix : Mass P X τ := ((CriticalGeometry.gaussianMassVariation px.weakSolution).1 l hl).1
  have iy : Mass P Y τ := ((CriticalGeometry.gaussianMassVariation py.weakSolution).1 l hl).1
  have ht : ∀ᵐ ω ∂P, τ ω + d.toNNReal ≤ l.toNNReal+d.toNNReal := ae_of_all _ fun _ => le_rfl
  have iu := finite_sub_pred (zoom_pred hτ hh px.paths.predictable k x)
    (zoom_pred hτ hh py.paths.predictable k x)
    (zoom_finite hτ hh k x px.paths.predictable ht (mx _))
    (zoom_finite hτ hh k x py.paths.predictable ht (my _))
  have hw := stopped px py hτ hh hG hB hsmall ix iy iu (pos l.toNNReal d.toNNReal hh x e) bal
  have he : hτ.measurableSpace = F l.toNNReal :=
    IsStoppingTime.measurableSpace_const F l.toNNReal
  rw [he] at hw
  simpa only [zoom,signed,sample,τ,Real.coe_toNNReal _ hl.le,Real.coe_toNNReal _ hd.le] using! hw

theorem white_balance (hg : γ < 1) :
    exponent 2 γ * (2-2*γ) = (3-2)/2 := by
  have h : 0 < 2-2*γ := by linarith
  unfold exponent
  field_simp

theorem linear_input_white (px : Gaussian.Solution W γ μ X u) (py : Gaussian.Solution W γ ν Y v)
    (pos : PositiveWindows W) (mx : ∀ T, SpaceMean P u T) (my : ∀ T, SpaceMean P v T)
    (hB : 0 < B) (hsmall : B ≤ whiteThreshold) :
    linearInput P F X Y u v 2 γ B (exponent 2 γ) := by
  refine ⟨_,errorCost_pos (Tail.gaussConst 1),fun n => ?_⟩
  have hd : 0 < scale n := by unfold scale; positivity
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
  refine ae_of_all _ fun x => ?_
  rw [witness_iff]
  exact physical px py pos mx my ((by positivity : 0 < 400*scale n).trans hl)
    hd x (white_balance px.admissible.2) hB hsmall

end Unified.Local20.Window.White

#check @Unified.Local20.Window.White.PositiveWindows
#print axioms Unified.Local20.Window.White.PositiveWindows
#check @Unified.Local20.Window.White.stopped
#print axioms Unified.Local20.Window.White.stopped
#check @Unified.Local20.Window.White.physical
#print axioms Unified.Local20.Window.White.physical
#check @Unified.Local20.Window.White.white_balance
#print axioms Unified.Local20.Window.White.white_balance
#check @Unified.Local20.Window.White.linear_input_white
#print axioms Unified.Local20.Window.White.linear_input_white
