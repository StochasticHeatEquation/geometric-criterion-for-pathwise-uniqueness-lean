import Unified.DotTakeover.LocalizedAncestor.Actual
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The time-space bracket is the iterated integral in sample-data.
The odd N case starts at the ceiling of N/2. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.DotTakeover.LocalizedAncestor
set_option maxHeartbeats 800000


def times := Icc (5/4 : ℝ) (3/2)
def timeLaw : Measure ℝ := volume.restrict times
def domain (d : ℝ) : Measure (ℝ × ℝ) := timeLaw.prod (space d)
instance : IsFiniteMeasure timeLaw := by unfold timeLaw times; infer_instance
instance (d : ℝ) : IsFiniteMeasure (domain d) := by unfold domain; infer_instance

def bracket (d : ℝ) (f : ℝ × ℝ → ℝ) :=
  ∫ t in times, ∫ x in centers d, f (t,x)

theorem bracket_eq {d : ℝ} {f : ℝ × ℝ → ℝ} (hf : Integrable f (domain d)) :
    bracket d f = ∫ p, f p ∂domain d := (integral_prod f hf).symm

theorem domain_volume : (domain 1).real univ = 1/2 := by
  have e := bracket_eq (d:=1) (integrable_const (1:ℝ))
  simp only [bracket,times,centers,integral_const,
    smul_eq_mul,mul_one] at e
  norm_num at e
  linarith

theorem in_domain : ∀ᵐ p ∂domain 1, p.1 ∈ times ∧ |p.2| ≤ 1 := by
  have t : ∀ᵐ t ∂timeLaw, t ∈ times := ae_restrict_mem measurableSet_Icc
  have y : ∀ᵐ y ∂space 1, y ∈ centers 1 := ae_restrict_mem measurableSet_Icc
  unfold domain
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae t,
    Measure.quasiMeasurePreserving_snd.ae y] with p a b
  exact ⟨a,abs_le.mpr b⟩

def scale (i : ℕ) : ℝ := (1/2 : ℝ)^i
def unitTime (D : ℝ) (i : ℕ) := scale i / D
def half (N : ℕ) := Finset.Icc ((N+1)/2) N

theorem half_iff {i N : ℕ} : i ∈ half N ↔ N ≤ 2*i ∧ i ≤ N := by
  rw [half,Finset.mem_Icc]
  omega

theorem scale_pos (i : ℕ) : 0 < scale i := by unfold scale; positivity

theorem small_indices (L : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ i ∈ half N, 3 ≤ i ∧ (L+1)*Real.sqrt (scale i) ≤ 1 := by
  have ha : Tendsto scale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hb : Tendsto (fun i => (L+1)*Real.sqrt (scale i)) atTop (𝓝 0) := by
    simpa using ha.sqrt.const_mul (L+1)
  obtain ⟨I,hI⟩ := eventually_atTop.mp (hb.eventually (gt_mem_nhds zero_lt_one))
  filter_upwards [eventually_ge_atTop (2*I+6)] with N hn i hi
  have := (half_iff.mp hi).1
  exact ⟨by omega, (hI i (by omega)).le⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω} {X Y : Paths.Process Ω}

def old (Q : Measure Ω) (X Y : Paths.Process Ω) (L C k : ℝ) (i : ℕ) :=
  mean Q X Y (scale i) (L*Real.sqrt (scale i)) (scale i) (C*scale i^k)

def localRead (Q : Measure Ω) (X Y : Paths.Process Ω) (D H C k : ℝ) (i : ℕ) :=
  let u := unitTime D i
  mean Q X Y (scale i) (Real.sqrt u) ((2*H+4)*u) (C*u^k)

def originalSum (Q : Measure Ω) (X Y : Paths.Process Ω) (L C k : ℝ) (N : ℕ)
    (p : ℝ × ℝ) :=
  ∑ i ∈ half N, scale i ^ (-(k+1/2)) * old Q X Y L C k i p

def localSum (Q : Measure Ω) (X Y : Paths.Process Ω) (D H C k : ℝ) (N : ℕ) :=
  ∑ i ∈ half N, unitTime D i ^ (-(k+1/2)) * bracket 2 (localRead Q X Y D H C k i)

def factor (D L k : ℝ) := D ^ (-(k+1/2)) * spread D L

theorem factor_pos {D L : ℝ} (hd : 0 < D) (hl : 0 < L) (k : ℝ) :
    0 < factor D L k := by unfold factor spread; positivity

theorem threshold_pos {D L C : ℝ} (hd : 0 < D) (hc : 0 < C) (k : ℝ) :
    0 < threshold D L C k := by unfold threshold distortion; positivity

theorem original_nonneg (Q : Measure Ω) (X Y : Paths.Process Ω) (L C k : ℝ)
    (N : ℕ) (p : ℝ × ℝ) : 0 ≤ originalSum Q X Y L C k N p :=
  Finset.sum_nonneg fun i _ => mul_nonneg
    (Real.rpow_nonneg (scale_pos i).le _) (mean_nonneg _ _ _ _ _ _ _ _)

variable [IsProbabilityMeasure Q] {L C D H k : ℝ}

theorem original_int (hr : Regular Q X Y) (L C k : ℝ) (N : ℕ) :
    Integrable (originalSum Q X Y L C k N) (domain 1) :=
  integrable_finsetSum _ (fun _ _ => (mean_int hr _ _ _ _ _).const_mul _)

theorem scale_move (hr : Regular Q X Y) (hH : 32 ≤ H) (hD : 2*(2*H+4) ≤ D)
    (hl : 0 < L) (i : ℕ) (hs : (L+1)*Real.sqrt (scale i) ≤ 1) :
    scale i ^ (-(k+1/2)) * (∫ p, old Q X Y L C k i p ∂domain 1) ≤
      factor D L k * (unitTime D i ^ (-(k+1/2)) *
        bracket 2 (localRead Q X Y D H (threshold D L C k) k i)) := by
  have dp : 0 < D := by linarith
  have hh := scale_pos i
  have hu : 0 < unitTime D i := div_pos hh dp
  have he : scale i = D*unitTime D i := (mul_div_cancel₀ _ dp.ne').symm
  have i₁ : Integrable (old Q X Y L C k i) (domain 1) := mean_int hr _ _ _ _ _
  have i₂ : Integrable (localRead Q X Y D H (threshold D L C k) k i) (domain 2) :=
    mean_int hr _ _ _ _ _
  have bound : bracket 1 (old Q X Y L C k i) ≤
      spread D L * bracket 2 (localRead Q X Y D H (threshold D L C k) k i) := by
    unfold bracket
    rw [← integral_const_mul]
    exact integral_mono i₁.integral_prod_left (i₂.integral_prod_left.const_mul _)
      (mean_move hr hh hu he (by linarith : 1 ≤ 2*H+4) hD hl hs)
  rw [← bracket_eq i₁]
  refine (mul_le_mul_of_nonneg_left bound (Real.rpow_nonneg hh.le (-(k+1/2)))).trans_eq ?_
  rw [he,Real.mul_rpow dp.le hu.le, factor]
  ring

theorem sum_move (hr : Regular Q X Y) (hH : 32 ≤ H) (hD : 2*(2*H+4) ≤ D)
    (hl : 0 < L) (N : ℕ) (hs : ∀ i ∈ half N, 3 ≤ i ∧ (L+1)*Real.sqrt (scale i) ≤ 1) :
    (∫ p, originalSum Q X Y L C k N p ∂domain 1) ≤
      factor D L k * localSum Q X Y D H (threshold D L C k) k N := by
  unfold originalSum localSum
  rw [integral_finsetSum _ (fun i _ =>
    (show Integrable (old Q X Y L C k i) (domain 1) from mean_int hr _ _ _ _ _).const_mul _),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [integral_const_mul]
  exact scale_move hr hH hD hl i (hs i hi).2

end Unified.DotTakeover.LocalizedAncestor
