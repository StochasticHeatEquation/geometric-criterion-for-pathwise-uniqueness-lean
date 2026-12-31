import Unified.Theory12.Driven
import Unified.MildGaussianBase

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

variable [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}
    {H : ℝ≥0 → Ω → ℝ → ℝ} {t : ℝ≥0} {X : Ω → ℝ}
    {G : ℝ × Ω × ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}

/-- The unstopped local Walsh identity. No expectation of the random clock
is assumed. The integrand is identified up to the native product measure. -/
def LocalRead (W : WhiteNoise P F) (t : ℝ≥0) (X : Ω → ℝ) (G : ℝ × Ω × ℝ → ℝ) :=
  ∃ H : ℝ≥0 → Ω → ℝ → ℝ, ∃ h : PredictableField F H, ∃ hi : LocallySquareIntegrable P H,
    zeroExtendField H =ᵐ[planeNoise P] G ∧ X =ᵐ[P] localIntegral W h hi t

def clip (τ : Ω → WithTop ℝ≥0) (G : ℝ × Ω × ℝ → ℝ) (z : ℝ × Ω × ℝ) :=
  if 0 < z.1.toNNReal ∧ (z.1.toNNReal : WithTop ℝ≥0) ≤ τ z.2.1 then G z else 0

omit m in
theorem clip_zero {z : ℝ × Ω × ℝ} (hk : G z = 0) (τ : Ω → WithTop ℝ≥0) : clip τ G z = 0 := by
  unfold clip
  split
  · exact hk
  · rfl

omit m in
theorem clip_eq (τ : Ω → WithTop ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) :
    zeroExtendField (stopField τ H) = clip τ (zeroExtendField H) := by
  ext z
  simp only [zeroExtendField,stopField,clip]
  split_ifs <;> rfl

def causal (t : ℝ≥0) (G : ℝ × Ω × ℝ → ℝ) :=
  ∀ z, z.1.toNNReal ∉ Set.Ioc 0 t → G z = 0

theorem clip_read (h : LocalRead W t X G) (hs : causal t G)
    (ht : IsStoppingTime F τ) (hi : MemLp (clip τ G) 2 (planeNoise P)) :
    ∃ Y, Reads W Y (clip τ G) ∧ ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ τ ω → X ω = Y ω := by
  obtain ⟨H,hp,hL,he,hx⟩ := h
  have he' : zeroExtendField (stopField τ H) =ᵐ[planeNoise P] clip τ G := by
    rw [clip_eq]
    filter_upwards [he] with z hz
    simp only [clip,hz]
  have hf := hi.ae_eq he'.symm
  refine ⟨integralUpTo W (hp.stopField ht) hf t,?_,?_⟩
  · refine reads_congr (reads_predictable ((hp.stopField ht).timeWindow 0 t)
      (timeWindow_memLp hf 0 t) (W := W)) EventuallyEq.rfl ?_
    filter_upwards [he'] with z hz
    by_cases ha : z.1.toNNReal ∈ Set.Ioc 0 t
    · simpa only [zeroExtendField,timeWindow,ite_eq_left ha] using hz.symm
    · rw [clip_zero (hs z ha)]
      simp [zeroExtendField,timeWindow,ha]
  · filter_upwards [hx,Gaussian.localIntegral_agrees_stop W hp hL ht hf t] with ω hω hω'
    exact fun h => hω.trans (hω' h)

theorem unclip_read (h : LocalRead W t X G) (hs : causal t G)
    (hi : MemLp G 2 (planeNoise P)) : Reads W X G := by
  have he : clip (fun _ => (t : WithTop ℝ≥0)) G = G := by
    ext z
    by_cases hz : z.1.toNNReal ∈ Set.Ioc 0 t
    · exact ite_eq_left (show 0 < z.1.toNNReal ∧ (z.1.toNNReal : WithTop ℝ≥0) ≤ t from
        ⟨hz.1,WithTop.coe_le_coe.mpr hz.2⟩)
    · exact (clip_zero (hs z hz) _).trans (hs z hz).symm
  obtain ⟨Y,hy,hx⟩ := clip_read h hs (isStoppingTime_const F t) (by rwa [he])
  rw [he] at hy
  exact reads_congr hy (hx.mono fun _ hw => hw le_rfl) EventuallyEq.rfl

variable {T ξ γ : ℝ} {μ : Measure ℝ} {u : ℝ≥0 → Ω → ℝ → ℝ}

def ray (T ξ γ : ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) (p : ℝ × ℝ) (z : ℝ × Ω × ℝ) :=
  freeImpulse T z.1 z.2.2 p * burn T ξ γ u z

def LocalLine (W : WhiteNoise P F) (μ : Measure ℝ) (T ξ γ : ℝ)
    (u : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  ∀ᵐ p ∂volume, p ∈ slab T → LocalRead W p.1.toNNReal
    (fun ω => row (frame T u) p ω - lineStart μ p) (ray T ξ γ u p)

omit m in
theorem ray_causal (T ξ γ : ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) (p : ℝ × ℝ) :
    causal p.1.toNNReal (ray T ξ γ u p) := by
  intro z hz
  by_cases he : z.1 ∈ Set.Ioo 0 T
  · have hn : p + (-z.1,(0:ℝ)) ∉ slab T := by
      intro hh
      have ha : 0 < p.1 + -z.1 := hh.1.1
      exact hz ⟨Real.toNNReal_pos.mpr he.1,Real.toNNReal_mono (by linarith)⟩
    simp [ray,freeImpulse,hn]
  · simp [ray,burn_confined T ξ γ u z he]

omit m in
theorem clip_ray (τ : Ω → WithTop ℝ≥0) (T ξ γ : ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) (p : ℝ × ℝ) :
    clip τ (ray T ξ γ u p) = ray T ξ γ (stopField τ u) p := by
  ext z
  simp only [clip,ray,burn,frame_value,stopField]
  split_ifs <;> simp [sigma0_zero]

end Unified.Theory12
