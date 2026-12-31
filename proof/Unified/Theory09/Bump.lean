import Unified.Theory09.RegularPass

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}

variable {K : ℝ → ℝ → ℝ} {B h l c η : ℝ} {φ : ℝ → ℝ} {n : ℕ}

variable {w : ℝ → ℝ} {b d : ℝ}

omit m in
theorem gap_push (u : Paths.Field Ω) (p : Ω × ℝ) (x : ℝ) (hd : 0 < d)
    (w G : ℝ → ℝ) :
    let N := normalized d x 1 w (leftField u p)
    leftSquare u (gapPair (weights w) d G) p = ∫ r, N r * ∫ s, G (r-s) * N s := by
  intro N
  have he (y : ℝ) : (∫ s, G (d*(y-x)-s)*N s) =
      ∫ z, w z * leftField u p z * G (d*(y-z)) := by
    have hx := normalized_push d x 1 hd w (leftField u p) (fun s => G (d*(y-x)-s))
    rw [inv_one,one_mul] at hx
    refine Eq.trans (integral_congr_ae (.of_forall fun s => mul_comm _ _)) (hx.trans ?_)
    apply integral_congr_ae
    filter_upwards with z
    rw [show d*(y-x)-d*(z-x) = d*(y-z) by ring]
  have hx := normalized_push d x 1 hd w (leftField u p) (fun r => ∫ s, G (r-s)*N s)
  rw [inv_one,one_mul] at hx
  refine Eq.trans ?_ hx.symm
  unfold leftSquare
  apply integral_congr_ae
  filter_upwards with y
  rw [he,← integral_mul_const,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold gapPair weights
  ring

theorem gap_swap (w G : ℝ → ℝ) (d : ℝ) (ν : FiniteMeasure ℝ) :
    squarePair (gapPair (weights w) (-d) G) ν = squarePair (gapPair (weights w) d G) ν := by
  have he : gapPair (weights w) (-d) G = fun y z => gapPair (weights w) d G z y := by
    funext y z
    simp only [gapPair,weights,neg_mul,← mul_neg,neg_sub,mul_comm (w y)]
  rw [he]
  exact integral_prod_swap (fun p : ℝ × ℝ => gapPair (weights w) d G p.1 p.2)

theorem bump_kernel (hh : 0 < h) (k x b : ℝ) (hc : Continuous φ) (hk : HasCompactSupport φ) :
    ∃ B, boundedKernel (gapPair (weights (weight h k x)) b φ) B := by
  obtain ⟨_,_,_,hw,_,_⟩ := jet_bounds hh k x b 0
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc
  exact ⟨_,gap_bounded hw b hc.measurable (C := C)
    (fun y => (Real.norm_eq_abs _).ge.trans (hC y))⟩

def diagonalMass (u : Paths.Field Ω) (d x : ℝ) (w : ℝ → ℝ) (p : Ω × ℝ) :=
  ∫ r, normalized d x 1 w (leftField u p) r ^ 2

omit [IsProbabilityMeasure P] in
theorem bump_transfer (H : Paths.PathData P F 2 μ X u) (σ : Ω → WithTop ℝ≥0)
    (hh : 0 < h) (k x : ℝ) (hd : 0 < d) (hb : b = d ∨ b = -d)
    (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ y, 0 ≤ φ y) (hi : (∫ y, φ y) = 1) (hη : 0 < η) :
    let w := weight h k x
    pairRead X (gapPair (weights w) b (dilate φ η)) =ᵐ[stopped P σ]
      fun p => diagonal (mollifierLaw φ) (normalized d x 1 w (leftField u p)) η := by
  intro w
  obtain ⟨h₁,h₂,_,_⟩ := dilate_data hc hk hn hi hη
  obtain ⟨_,hB⟩ := bump_kernel hh k x d h₁ h₂
  filter_upwards [stopped_pairs H σ hB] with p hp
  have he : squarePair (gapPair (weights w) b (dilate φ η)) (preState X p) =
      squarePair (gapPair (weights w) d (dilate φ η)) (preState X p) := by
    rcases hb with h'|h' <;> rw [h']
    exact gap_swap ..
  unfold pairRead
  rw [he]
  exact hp.trans ((gap_push u p x hd w _).trans (diag_dilate hc hn hη _))

variable [F.IsRightContinuous] [F.IsComplete P]

/-- Both orientations have the same diagonal. The common integrable
majorant charges the stopped square clock, independently of η. -/
theorem bump_passes (H : Paths.PathData P F 2 μ X u) (ha : 0 < a)
    (j : ℝ) (n : ℕ) (T t : ℝ≥0) (hh : 0 < h) (k x : ℝ)
    (hd : 0 < d) (hb : b = d ∨ b = -d) (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ y, 0 ≤ φ y) (hi : (∫ y, φ y) = 1) :
    let ν := stopped P (shapeStop X u a j n T t)
    let w := weight h k x
    let R := fun η => pairRead X (gapPair (weights w) b (dilate φ η))
    let D := diagonalMass u d x w
    passes ν R D ∧ ∀ η, 0 < η → ∀ᵐ p ∂ν, |R η p| ≤ D p := by
  intro ν w R D
  let σ := shapeStop X u a j n T t
  let N := fun p => normalized d x 1 w (leftField u p)
  have hσ : IsStoppingTime F σ := shapeStop_time H ha j n T t
  have hle : σ ≤ energyStop (rootRate u 2) n :=
    fun _ => (min_le_right ..).trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_right ..)))
  obtain ⟨h2,hclock⟩ := stopped_square (P := P) H.predictable hσ hle
  have hu := measurable_leftField H.predictable
  have hw : Measurable w := weight_measurable hh k x
  obtain ⟨_,_,W,_,hW⟩ := weight_jet hh k x
  have hw' : ∀ y, |w y| ≤ W := fun y => (hW y).1
  have he (η) (hη : 0 < η) := bump_transfer H σ hh k x hd hb hc hk hn hi hη
  have hN : Measurable (Function.uncurry N) := by
    have h' : Measurable (fun p : (Ω × ℝ) × ℝ => leftField u p.1 (x+d⁻¹*p.2)) :=
      hu.comp (measurable_fst.prodMk (measurable_const.add (measurable_const.mul measurable_snd)))
    exact measurable_const.mul ((hw.comp
      (measurable_const.add (measurable_const.mul measurable_snd))).mul h')
  have hD : Integrable D ν := by
    refine (hclock.const_mul ((d*1)⁻¹ ^ 2 * W^2 * d)).mono'
      ((hN.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable ?_
    filter_upwards [h2] with p hp
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ D p from integral_nonneg fun _ => sq_nonneg _)]
    exact (normalized_energy (x := x) hd zero_lt_one le_rfl hw hw'
      (hu.comp measurable_prodMk_left) hp).2
  have := law_prob hc hk hn hi
  refine ⟨⟨?_,hD,?_⟩,?_⟩
  · intro η hη
    obtain ⟨h₁,h₂,_,_⟩ := dilate_data hc hk hn hi hη
    obtain ⟨_,hB⟩ := bump_kernel hh k x b h₁ h₂
    exact (stopped_kernel H ha j n T t hB).1
  · have ht := normalized_stopped_limit (mollifierLaw φ) x hd zero_lt_one
      (z := fun _ => 1) (.of_forall fun _ => le_rfl) hw hw' measurable_const hu h2 hclock
    refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact integral_congr_ae (he η hη).symm
  · intro η hη
    filter_upwards [h2,he η hη] with p hp he'
    change |pairRead X (gapPair (weights w) b (dilate φ η)) p| ≤ _
    rw [he']
    exact diagonal_bound (mollifierLaw φ) (hN.comp measurable_prodMk_left)
      (normalized_energy (x := x) hd zero_lt_one le_rfl hw hw'
        (hu.comp measurable_prodMk_left) hp).1 η

end Unified.Theory09
