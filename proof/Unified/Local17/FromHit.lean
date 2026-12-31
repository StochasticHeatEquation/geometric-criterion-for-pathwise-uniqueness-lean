import Unified.Local17.PhysicalHit
import Unified.Local17.JointFromScaling
import Unified.Local17.PhysicalSpectral
import Unified.Local17.StrictUpper

/-! Spectral normalization from a hit-cover bound. No radius limit, upper
radius estimate, or choice of spectral exponent is required as input.
The lower endpoint r = sqrt b is retained, hence ρ ≤ 1/2. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

variable {K : Law} {k b M C : ℝ}

def shortControl (K : Law) (k b C : ℝ) : Prop :=
  ∀ (r : ℝ) (F : State → ℝ), discreteLimit K k b r (1/8) F →
    ∀ s ∈ Icc b 1, ∀ μ, act (full K k s) (restoreZero 0 F) μ ≤ C * restoreZero 0 V μ

theorem from_hit_control [∀ t, IsMarkovKernel (K t)]
    (hb : b ∈ Ioo (0:ℝ) (1/16))
    (law : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, heatRead K s μ)
    (z : scaling K k) (ck : ∀ t u, K u ∘ₖ K t = K (t+u))
    (hm : 0 < M)
    (off : ∀ μ ∉ box Y Z M, act (transition K k b) V μ ≤ b ^ (3/2:ℝ) * V μ)
    (aux : ∀ u ∈ ({1/8, 3/8} : Set ℝ), ∀ μ ∉ box Y Z M,
      act (transition K k b) (auxWeight Y Z u) μ ≤ b ^ (3/2:ℝ) * auxWeight Y Z u μ)
    (sm : Smoothing (transition K k b) V (modulus Y cost (1/8)))
    (vague : testSmoothing (transition K k b) (1/8)) (access : zoomAccess K k b)
    (hit : shortHits K k b) (hc : 0 ≤ C) (sc : shortControl K k b C)
    {B D : ℝ} (hB : 0 < B) (hd : 0 < D)
    {Ω : Type*} [MeasurableSpace Ω] {p : Measure Ω} [IsProbabilityMeasure p]
    {H : Set Ω} (ph : 0 < p.real H)
    {N : ℕ → ℕ} {A : ∀ n, Fin (N n) → Set Ω} {x : ∀ n, Fin (N n) → FM}
    (cover : ∀ n, H ⊆ ⋃ i, A n i)
    (num : ∀ n, (N n : ℝ) ≤ B * (b ^ (1/2 : ℝ))⁻¹ ^ n)
    (events : ∀ n i, p.real (A n i) ≤
      B * (act (full K k b))^[n] (restoreZero 0 V) (x n i))
    (weights : ∀ n i, restoreZero 0 V (x n i) ≤ D) :
    let r := radius (transition K k b)
    let ρ := Real.log r / Real.log b
    radiusLimit (transition K k b) r ∧ r ∈ Ico (b ^ (1/2:ℝ)) 1 ∧
    ρ ∈ Ioc (0:ℝ) (1/2) ∧ b ^ ρ = r ∧
    (∃ F, discreteLimit K k b r (1/8) F ∧ positiveBoxes (restoreZero 0 F)) ∧
    ∃ G : FM → ℝ, Measurable G ∧ G 0 = 0 ∧ (∀ μ, 0 ≤ G μ) ∧
      HasWeightedNorm V (fun μ => G μ.val) 1 ∧ positiveBoxes G ∧
      ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus k s G μ = s ^ ρ * G μ := by
  let r := radius (transition K k b)
  let ρ := Real.log r / Real.log b
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  have rd := law b ⟨bi.1,bi.2.le⟩
  have hq : b ^ (3/2:ℝ) ∈ Ico (0:ℝ) 1 :=
    ⟨Real.rpow_nonneg bi.1.le _,Real.rpow_lt_one bi.1.le bi.2 (by norm_num)⟩
  have low : b ^ (1/2:ℝ) ≤ r := physical_hit bi rd hm hq.1 off hB hd ph cover num events weights
  have qr := (Real.rpow_lt_rpow_of_exponent_gt bi.1 bi.2
    (by norm_num : (1/2:ℝ) < 3/2)).trans_le low
  have rad := radius_limit bi rd hm hq.1 off
  obtain ⟨F,lim⟩ := physical_extraction bi rd (θ := 1/8) (by constructor <;> norm_num)
    hm hq.1 qr rad off aux sm vague
  have rp := hq.1.trans_lt qr
  have high : r < 1 := strict_upper bi rd hm hq off access lim
  have pos := positive_boxes access vague rp rd lim
  obtain ⟨hρ,eq,_⟩ := exponent_of_radius bi low high.le
  have pp : 0 < ρ := div_pos_of_neg_of_neg (Real.log_neg rp high) (Real.log_neg bi.1 bi.2)
  refine ⟨rad,⟨low,high⟩,⟨pp,hρ.2⟩,eq,⟨F,lim,pos⟩,?_⟩
  have lim' : discreteLimit K k b (b ^ ρ) (1/8) F := by
    rw [show b ^ ρ = r from eq]
    exact lim
  exact physical_normalization bi pp.le lim' pos law hit (scale_law z ck)
    hc (orbit_joint (joint_of_scaling z) (restore_meas lim.2.1) k)
    (sc _ _ lim)

theorem from_hit [∀ t, IsMarkovKernel (K t)]
    (hb : b ∈ Ioo (0:ℝ) (1/16))
    (law : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, heatRead K s μ)
    (z : scaling K k) (ck : ∀ t u, K u ∘ₖ K t = K (t+u))
    (hm : 0 < M)
    (off : ∀ μ ∉ box Y Z M, act (transition K k b) V μ ≤ b ^ (3/2:ℝ) * V μ)
    (aux : ∀ u ∈ ({1/8, 3/8} : Set ℝ), ∀ μ ∉ box Y Z M,
      act (transition K k b) (auxWeight Y Z u) μ ≤ b ^ (3/2:ℝ) * auxWeight Y Z u μ)
    (sm : Smoothing (transition K k b) V (modulus Y cost (1/8)))
    (vague : testSmoothing (transition K k b) (1/8)) (access : zoomAccess K k b)
    (hit : shortHits K k b) (hc : 0 ≤ C) (sq : shortSquares K k b C)
    {B D : ℝ} (hB : 0 < B) (hd : 0 < D)
    {Ω : Type*} [MeasurableSpace Ω] {p : Measure Ω} [IsProbabilityMeasure p]
    {H : Set Ω} (ph : 0 < p.real H)
    {N : ℕ → ℕ} {A : ∀ n, Fin (N n) → Set Ω} {x : ∀ n, Fin (N n) → FM}
    (cover : ∀ n, H ⊆ ⋃ i, A n i)
    (num : ∀ n, (N n : ℝ) ≤ B * (b ^ (1/2 : ℝ))⁻¹ ^ n)
    (events : ∀ n i, p.real (A n i) ≤
      B * (act (full K k b))^[n] (restoreZero 0 V) (x n i))
    (weights : ∀ n i, restoreZero 0 V (x n i) ≤ D) :
    let r := radius (transition K k b)
    let ρ := Real.log r / Real.log b
    radiusLimit (transition K k b) r ∧ r ∈ Ico (b ^ (1/2:ℝ)) 1 ∧
    ρ ∈ Ioc (0:ℝ) (1/2) ∧ b ^ ρ = r ∧
    (∃ F, discreteLimit K k b r (1/8) F ∧ positiveBoxes (restoreZero 0 F)) ∧
    ∃ G : FM → ℝ, Measurable G ∧ G 0 = 0 ∧ (∀ μ, 0 ≤ G μ) ∧
      HasWeightedNorm V (fun μ => G μ.val) 1 ∧ positiveBoxes G ∧
      ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus k s G μ = s ^ ρ * G μ := by
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  exact from_hit_control hb law z ck hm off aux sm vague access hit (Real.sqrt_nonneg C)
    (fun _ _ lim => short_bound bi lim law hc sq) hB hd ph cover num events weights

end Unified.Local17.Physical
