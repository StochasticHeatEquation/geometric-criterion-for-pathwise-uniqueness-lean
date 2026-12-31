import Unified.Local17.JointScale
import Unified.Local17.PhysicalNormalization

/-! Assembly of the eigenfunction and its scale normalization. The strict
radius inequalities and the stochastic estimates remain separate inputs.
The argument covers the endpoints ρ=0 and ρ=1/2 as well. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

variable {K : Law} {k b r q θ M C ρ : ℝ} {F : State → ℝ}

def shortSquares (K : Law) (k b C : ℝ) : Prop :=
  ∀ s ∈ Icc b 1, ∀ μ,
    (∫⁻ ν, ENNReal.ofReal ((restoreZero 0 V ν)^2) ∂full K k s μ) ≤
    ENNReal.ofReal (C * (restoreZero 0 V μ)^2)

theorem short_bound (hb : b ∈ Ioo (0:ℝ) 1) (lim : discreteLimit K k b r θ F)
    (law : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, heatRead K s μ)
    (hc : 0 ≤ C) (sq : shortSquares K k b C) (s : ℝ) (hs : s ∈ Icc b 1) (μ : FM) :
    act (full K k s) (restoreZero 0 F) μ ≤ Real.sqrt C * restoreZero 0 V μ := by
  let Q := full K k s μ
  let W := restoreZero 0 V
  let f := restoreZero 0 F
  let m := ∫ ν, f ν ∂Q
  have sp := hb.1.trans_le hs.1
  have rd := law s ⟨sp,hs.2⟩ μ
  let _ : IsProbabilityMeasure Q := ⟨full_mass k μ rd⟩
  have mf := full_integrable lim sp μ rd
  have nn := full_pos lim
  obtain ⟨_,_,_,_,_,eig,_⟩ := lim
  have cmp (ν) : f ν ≤ W ν := by
    by_cases z : ν = 0
    · simp [f,W,z]
    · let x : State := ⟨ν,z⟩
      change restoreZero 0 F x.val ≤ restoreZero 0 V x.val
      rw [restoreZero_val,restoreZero_val]
      exact (eig x).2.1
  have mw : Measurable W := restore_meas (measurable_weight my mz (1/4) 8)
  have sn : 0 ≤ᵐ[Q] (fun ν => W ν ^ 2) := ae_of_all _ fun ν => sq_nonneg _
  have i : Integrable (fun ν => W ν ^ 2) Q :=
    (lintegral_ofReal_ne_top_iff_integrable (mw.pow_const (2:ℕ)).aestronglyMeasurable sn).mp
      ((sq s hs μ).trans_lt ENNReal.ofReal_lt_top).ne
  have a := sq s hs μ
  rw [← ofReal_integral_eq_lintegral_ofReal i sn,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (sq_nonneg _))] at a
  have u : (∫ ν, 2*m * f ν - m^2 ∂Q) ≤ ∫ ν, W ν ^ 2 ∂Q := by
    apply integral_mono ((mf.const_mul (2*m)).sub (integrable_const _)) i
    intro ν
    change 2*m*f ν-m^2 ≤ W ν^2
    have lo : 0 ≤ f ν := nn ν
    nlinarith [cmp ν,sq_nonneg (f ν-m)]
  rw [integral_sub (mf.const_mul (2*m)) (integrable_const _), integral_const_mul,
    integral_const,probReal_univ,one_smul] at u
  have v : m^2 ≤ C * W μ^2 := by
    calc
      _ = 2*m*m-m^2 := by ring
      _ ≤ _ := u.trans a
  have wp : 0 ≤ W μ := (nn μ).trans (cmp μ)
  have h := Real.sqrt_le_sqrt v
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hc, Real.sqrt_sq wp] at h
  exact (le_abs_self m).trans h

theorem spectral_normalization [∀ t, IsMarkovKernel (K t)]
    (hb : b ∈ Ioo (0:ℝ) (1/16)) (hp : 0 ≤ ρ)
    (law : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, heatRead K s μ)
    (joint : jointLaw K) (z : scaling K k) (ck : ∀ t u, K u ∘ₖ K t = K (t+u))
    (hm : 0 < M) (hq : 0 ≤ q) (hr : q < b ^ ρ)
    (rad : radiusLimit (transition K k b) (b ^ ρ))
    (off : ∀ μ ∉ box Y Z M, act (transition K k b) V μ ≤ q * V μ)
    (aux : ∀ u ∈ ({1/8, 3/8} : Set ℝ), ∀ μ ∉ box Y Z M,
      act (transition K k b) (auxWeight Y Z u) μ ≤ q * auxWeight Y Z u μ)
    (sm : Smoothing (transition K k b) V (modulus Y cost (1/8)))
    (vague : testSmoothing (transition K k b) (1/8)) (access : zoomAccess K k b)
    (hit : shortHits K k b) (hc : 0 ≤ C) (sq : shortSquares K k b C) :
    (∃ F, discreteLimit K k b (b ^ ρ) (1/8) F ∧ positiveBoxes (restoreZero 0 F)) ∧
    ∃ H : FM → ℝ, Measurable H ∧ H 0 = 0 ∧ (∀ μ, 0 ≤ H μ) ∧
      HasWeightedNorm V (fun μ => H μ.val) 1 ∧ positiveBoxes H ∧
      ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus k s H μ = s ^ ρ * H μ := by
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  have rd := law b ⟨bi.1,bi.2.le⟩
  obtain ⟨F,lim⟩ := physical_extraction bi rd (θ := 1/8) (by constructor <;> norm_num)
    hm hq hr rad off aux sm vague
  have pos := positive_boxes access vague (hq.trans_lt hr) rd lim
  have mf : Measurable (restoreZero 0 F) := restore_meas lim.2.1
  exact ⟨⟨F,lim,pos⟩,physical_normalization bi hp lim pos law hit (scale_law z ck)
    (Real.sqrt_nonneg C) (orbit_joint joint mf k) (short_bound bi lim law hc sq)⟩

end Unified.Local17.Physical
