import Unified.AbsorbedSpectral.Moment

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal Unified.JointTransport.Rigidity
namespace Unified.AbsorbedSpectral
open JointTransport.Rigidity
open Local17 Local17.Physical
universe v
attribute [local instance] RawPair.m RawPair.pr RawPair.rc RawPair.ic

variable {i : Option Stable.Index} {γ k r r1 : ℝ} {Φ : FM → ℝ}

def stateBound (r1 k : ℝ) (μ : FM) := (1-r1)^(-k) * (Real.sqrt 128 * moment μ 128)

theorem raw_zoom_mean_bound (w : RawPair.{v} i γ) {s : ℝ}
    (hs : s ∈ Icc r r1) (hr : 0 < r) (hr1 : r1 < 1) (hk : 0 ≤ k) (j : Fin 2) :
    (∫ a, moment (zoomed k s (pairVec w.X w.U j) a) 128 ∂w.P) ≤
      stateBound r1 k (pairVec w.μ w.ν j) := by
  have hpos : s ∈ Ioo (0:ℝ) 1 := ⟨hr.trans_le hs.1,hs.2.trans_lt hr1⟩
  rw [(raw_zoom_mean w hpos k j).2]
  have hB : 1+127*(1-s) ∈ Icc (1:ℝ) 128 := by constructor <;> linarith [hpos.1,hpos.2]
  have hwide := wide_time hB (pairVec w.μ w.ν j)
  have hpow : (1-s)^(-k) ≤ (1-r1)^(-k) :=
    Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hr1) (by linarith [hs.2]) (neg_nonpos.mpr hk)
  have hn : 0 ≤ Real.sqrt (128:ℝ)*moment (pairVec w.μ w.ν j) 128 :=
    mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ => heatKernel_nonneg _ _)
  unfold stateBound
  exact (mul_le_mul_of_nonneg_left hwide (Real.rpow_nonneg (sub_nonneg.mpr hpos.2.le) _)).trans
    (mul_le_mul_of_nonneg_right hpow hn)

theorem raw_error_bound (w : RawPair.{v} i γ) {s : ℝ}
    (hs : s ∈ Icc r r1) (hr : 0 < r) (hr1 : r1 < 1) (hk : 0 ≤ k)
    (mΦ : Measurable Φ) (hΦ : ∀ μ, 0 ≤ Φ μ ∧ Φ μ ≤ wide μ)
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (c : ℝ) :
    error Φ k c s w ≤ 1+stateBound r1 k w.μ + |c| * (1+stateBound r1 k w.ν) := by
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨hr.trans_le hs.1,hs.2.trans_lt hr1⟩
  have hi := raw_error_integrable (k:=k) w hs' mΦ hΦ hg c
  have h1 := (raw_zoom_mean w hs' k 0).1
  have h2 := (raw_zoom_mean w hs' k 1).1
  let Z1 a := 1+moment (zoomed k s w.X a) 128
  let Z2 a := 1+moment (zoomed k s w.U a) 128
  have i1 : Integrable Z1 w.P := (integrable_const _).add h1
  have i2 : Integrable Z2 w.P := (integrable_const _).add h2
  have hmono : ∀ a, |Φ (zoomed k s w.X a)-c*Φ (zoomed k s w.U a)| ≤ Z1 a+|c| * Z2 a := by
    intro a
    have h0 := abs_sub_le (Φ (zoomed k s w.X a)) 0 (c*Φ (zoomed k s w.U a))
    have h : |Φ (zoomed k s w.X a)-c*Φ (zoomed k s w.U a)| ≤ |Φ (zoomed k s w.X a)| + |c*Φ (zoomed k s w.U a)| := by
      simpa only [sub_zero,zero_sub,abs_neg] using h0
    rw [abs_mul] at h
    exact h.trans (add_le_add (spectral_le_one_Y hΦ _) (mul_le_mul_of_nonneg_left
      (spectral_le_one_Y hΦ _) (abs_nonneg _)))
  have h := integral_mono hi (i1.add (i2.const_mul |c|)) hmono
  change error Φ k c s w ≤ ∫ a, Z1 a + |c| * Z2 a ∂w.P at h
  rw [integral_add i1 (i2.const_mul |c|),integral_const_mul] at h
  have hB1 := raw_zoom_mean_bound (k:=k) w hs hr hr1 hk 0
  have hB2 := raw_zoom_mean_bound (k:=k) w hs hr hr1 hk 1
  simp only [pairVec_zero] at h1 hB1
  simp only [pairVec_one] at h2 hB2
  have hI1 : (∫ a, Z1 a ∂w.P) ≤ 1+stateBound r1 k w.μ := by
    unfold Z1
    rw [integral_add (integrable_const _) h1,integral_const,probReal_univ,one_smul]
    exact add_le_add le_rfl hB1
  have hI2 : (∫ a, Z2 a ∂w.P) ≤ 1+stateBound r1 k w.ν := by
    unfold Z2
    rw [integral_add (integrable_const _) h2,integral_const,probReal_univ,one_smul]
    exact add_le_add le_rfl hB2
  exact h.trans (add_le_add hI1 (mul_le_mul_of_nonneg_left hI2 (abs_nonneg _)))

theorem raw_errorSup_bdd (w : RawPair.{v} i γ) (hr : 0 < r) (hr1 : r1 < 1) (hk : 0 ≤ k)
    (mΦ : Measurable Φ) (hΦ : ∀ μ, 0 ≤ Φ μ ∧ Φ μ ≤ wide μ)
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (c : ℝ) :
    BddAbove ((fun s => error Φ k c s w) '' Icc r r1) := by
  refine ⟨1+stateBound r1 k w.μ + |c| * (1+stateBound r1 k w.ν),?_⟩
  rintro y ⟨s,hs,rfl⟩
  exact raw_error_bound w hs hr hr1 hk mΦ hΦ hg c

theorem raw_error_le_sup (w : RawPair.{v} i γ) {s : ℝ}
    (hs : s ∈ Icc r r1) (hr : 0 < r) (hr1 : r1 < 1) (hk : 0 ≤ k)
    (mΦ : Measurable Φ) (hΦ : ∀ μ, 0 ≤ Φ μ ∧ Φ μ ≤ wide μ)
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (c : ℝ) :
    error Φ k c s w ≤ errorSup Φ k r r1 c w :=
  le_csSup (raw_errorSup_bdd w hr hr1 hk mΦ hΦ hg c) (mem_image_of_mem _ hs)

end Unified.AbsorbedSpectral
#print axioms Unified.AbsorbedSpectral.raw_error_le_sup
