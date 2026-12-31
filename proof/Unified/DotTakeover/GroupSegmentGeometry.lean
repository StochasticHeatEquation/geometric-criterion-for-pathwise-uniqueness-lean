import Unified.Local17.UnitMean
import Unified.Local16.MassBias

/- Geometry of the simultaneous-segment-tail window. The B process is
   evaluated on the original path, and the rescaled heat read is the
   actual focus pushforward. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.DotTakeover.Segment
open Unified.Local17.Physical (FM focus moment focus_probe centered moment_meas)
variable {Ω : Type*} {Y : Paths.Process Ω} {k c p K C D s δ x : ℝ} {J i l : ℕ}

def scale (i : ℕ) : ℝ := (1/2:ℝ)^i
def v (J i : ℕ) : ℝ≥0 := (scale i - scale J).toNNReal
def frac (i l : ℕ) := scale (l-i)
def horizon (i l : ℕ) := 33 - frac i l
def along (r : ℝ≥0) (s t : ℝ) : ℝ≥0 := ((r:ℝ) + s*t).toNNReal

theorem scale_pos (i : ℕ) : 0 < scale i := by unfold scale; positivity

theorem scale_anti : Antitone scale :=
  antitone_nat_of_succ_le fun n => by
    unfold scale
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)

theorem scale_one (i : ℕ) : scale i ≤ 1 := by
  simpa [scale] using scale_anti (Nat.zero_le i)

theorem v_coe (hi : i ≤ J) : (v J i : ℝ) = scale i - scale J :=
  Real.coe_toNNReal _ (sub_nonneg.mpr (scale_anti hi))

theorem v_le (hi : i ≤ J) : (v J i : ℝ) ≤ 1 :=
  (v_coe hi).le.trans ((sub_le_self _ (scale_pos _).le).trans (scale_one _))

theorem v_anti : Antitone (v J) :=
  fun _ _ h => Real.toNNReal_mono (sub_le_sub (scale_anti h) le_rfl)

theorem frac_mul (hi : i ≤ l) : scale i * frac i l = scale l := by
  unfold frac scale
  rw [← pow_add,Nat.add_sub_of_le hi]

theorem frac_mem (i l : ℕ) : frac i l ∈ Ioc (0:ℝ) 1 :=
  ⟨scale_pos _,scale_one _⟩

theorem horizon_mem (i l : ℕ) : horizon i l ∈ Icc (31 + frac i l) 34 := by
  unfold horizon
  obtain ⟨h,h'⟩ := frac_mem i l
  constructor <;> linarith

theorem step_len (hl : 1 ≤ l) (hj : l ≤ J) :
    (v J (l-1):ℝ) = v J l + scale l := by
  rw [v_coe (show l-1 ≤ J by omega),v_coe hj]
  obtain _|n := l
  · omega
  simp only [Nat.succ_sub_one,scale,pow_succ]
  ring

theorem along_zero (r : ℝ≥0) (s : ℝ) : along r s 0 = r := by simp [along]

theorem along_coe {r : ℝ≥0} {q : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q) :
    (along r s q : ℝ) = r + s*q :=
  Real.coe_toNNReal _ (add_nonneg r.val_nonneg (mul_nonneg hs hq))

theorem finish (hi : i < l) (hj : l ≤ J) :
    along (v J l) (scale i) (frac i l) = v J (l-1) := by
  apply NNReal.eq
  rw [along_coe (scale_pos i).le (frac_mem i l).1.le,frac_mul hi.le,
    step_len (by omega) hj]

theorem along_image {r : ℝ≥0} (hs : 0 < s) (hd : 0 < δ) :
    along r s '' Icc (0:ℝ) δ = Icc r (along r s δ) := by
  ext t
  constructor
  · rintro ⟨q,hq,rfl⟩
    simp only [mem_Icc,← NNReal.coe_le_coe,along_coe hs.le hq.1,along_coe hs.le hd.le]
    exact ⟨le_add_of_nonneg_right (mul_nonneg hs.le hq.1),
      by linarith [mul_le_mul_of_nonneg_left hq.2 hs.le]⟩
  intro ht
  have ha := NNReal.coe_le_coe.mpr ht.1
  have hb := NNReal.coe_le_coe.mpr ht.2
  rw [along_coe hs.le hd.le] at hb
  have hn : 0 ≤ ((t:ℝ)-r)/s := div_nonneg (sub_nonneg.mpr ha) hs.le
  refine ⟨((t:ℝ)-r)/s,⟨hn,(div_le_iff₀ hs).mpr (by nlinarith)⟩,?_⟩
  apply NNReal.eq
  rw [along_coe hs.le hn,mul_div_cancel₀ _ hs.ne']
  ring

def B (Y : Paths.Process Ω) (k : ℝ) (J i : ℕ) (t : ℝ≥0) (w : Ω) :=
  scale i ^ (-k) * HeatStart.evolve (Y t w) (32*scale i + v J i - t) 0

def zoomB (Y : Paths.Process Ω) (k : ℝ) (r : ℝ≥0) (s D q : ℝ) (w : Ω) :=
  moment (focus s k 0 (Y (along r s q) w)) (D-q)

theorem B_nonneg (Y : Paths.Process Ω) (k : ℝ) (J i : ℕ) (t : ℝ≥0) (w : Ω) :
    0 ≤ B Y k J i t w :=
  mul_nonneg (Real.rpow_nonneg (scale_pos _).le _) (HeatStart.nonneg _ _ _)

theorem zoomB_eq (hi : i < l) (hj : l ≤ J)
    {q : ℝ} (hq : q ∈ Icc (0:ℝ) (frac i l)) (w : Ω) :
    zoomB Y k (v J l) (scale i) (horizon i l) q w =
      B Y k J i (along (v J l) (scale i) q) w := by
  have hh : 0 < horizon i l - q := by linarith [(horizon_mem i l).1,hq.2]
  rw [zoomB,focus_probe (scale_pos i) hh,B,centered]
  have e : scale i * (horizon i l - q) =
      32 * scale i + v J i - (along (v J l) (scale i) q : ℝ) := by
    rw [along_coe (scale_pos _).le hq.1,v_coe (hi.le.trans hj),v_coe hj,horizon]
    nlinarith [frac_mul hi.le]
  rw [e]

def swing {A : Type*} (f : A → ℝ) (a b : A) [Preorder A] : ℝ :=
  sSup ((fun t => |f t - f a|) '' Icc a b)

theorem swing_zoom (hi : i < l) (hj : l ≤ J) (w : Ω) :
    swing (fun q => zoomB Y k (v J l) (scale i) (horizon i l) q w) 0 (frac i l) =
    swing (fun t => B Y k J i t w) (v J l) (v J (l-1)) := by
  unfold swing
  have h := along_image (r:=v J l) (scale_pos i) (frac_mem i l).1
  rw [finish hi hj] at h
  rw [← h,image_image]
  congr 1
  apply Set.image_congr
  intro q hq
  dsimp only
  rw [zoomB_eq hi hj hq,zoomB_eq hi hj (left_mem_Icc.mpr (frac_mem i l).1.le),along_zero]

end Unified.DotTakeover.Segment
#print axioms Unified.DotTakeover.Segment.swing_zoom
