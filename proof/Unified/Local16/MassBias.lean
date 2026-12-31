import Unified.Local16.Bias
import Unified.Local16.TrueMass

/-! Apply the finite-grid likelihood estimate to the regularized pair.
The mass density can vanish under P. Only one-way absolute continuity is used. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

def ratio (X Y : Paths.Process Ω) (d : ℝ) (t : ℝ≥0) (ω : Ω) :=
  massDifference X Y ω t / d

theorem ratio_paths (hx : JumpEquation D (shifted A ξ γ) μ X u)
    (hy : JumpEquation D (shifted A ξ γ) ν Y v) (d : ℝ) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => ratio X Y d t ω) := by
  have hm := NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω := ℝ))
  filter_upwards [hx.paths.cadlag,hy.paths.cadlag] with ω h k
  exact ((h.continuous_comp hm).sub (k.continuous_comp hm)).continuous_comp
    (continuous_id.div_const d)

theorem ratio_initial (hx : JumpEquation D (shifted A ξ γ) μ X u)
    (hy : JumpEquation D (shifted A ξ γ) ν Y v) (hd : 0 < d)
    (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) :
    ∀ᵐ ω ∂P, ratio X Y d 0 ω = 1 := by
  filter_upwards [hx.paths.initial,hy.paths.initial] with ω h k
  rw [ratio,massDifference,h,k,he,div_self hd.ne']

omit [IsProbabilityMeasure P] in
theorem ratio_nonneg (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) : ∀ᵐ ω ∂P, ∀ t, 0 ≤ ratio X Y d t ω := by
  filter_upwards [ho] with ω h t
  apply div_nonneg _ hd.le
  apply sub_nonneg.mpr
  apply NNReal.coe_le_coe.mpr
  rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass]
  exact h t univ

variable [F.IsComplete P] [F.IsRightContinuous]

theorem ratio_martingale (hA : Bornology.IsBounded A)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (hu : RootBound a P A ξ γ u) (hv : RootBound a P A ξ γ v) (d : ℝ) :
    Martingale (ratio X Y d) F P := by
  have he : ratio X Y d = d⁻¹ • (fun t ω => massDifference X Y ω t) := by
    funext t ω
    simp only [ratio,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  rw [he]
  exact (mass_difference_martingale hA hx hy hu hv).smul _

theorem mass_bias (hA : Bornology.IsBounded A)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (hu : RootBound a P A ξ γ u) (hv : RootBound a P A ξ γ v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let Q := Bias.law P (ratio X Y d) T
    IsProbabilityMeasure Q ∧
    (∀ᵐ ω ∂Q, ∃ b : ℝ, 0 < b ∧ ∀ t ≤ T, b ≤ massDifference X Y ω t ∧
        b ≤ Function.leftLim (massDifference X Y ω) t) ∧
    ∀ s ≤ T, ∀ B : Set Ω, MeasurableSet[F s] B → ∀ r : ℝ, 0 ≤ r →
      Q (B ∩ {ω | ∃ t ∈ Icc s T, massDifference X Y ω t < r * massDifference X Y ω s}) ≤
        ENNReal.ofReal r * Q B := by
  intro Q
  have hm := ratio_martingale hA hx hy hu hv d
  have hn := ratio_nonneg ho hd
  have h0 := ratio_initial hx hy hd he
  have hc := ratio_paths hx hy d
  refine ⟨Bias.probability hm hn h0 T,?_,?_⟩
  · have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
    filter_upwards [Bias.positive hm hn hc h0 T,(ratio_paths hx hy 1).filter_mono hac.ae_le] with ω hw h
    obtain ⟨b,hb,hb'⟩ := hw
    have hk : IsCadlag (massDifference X Y ω) := by
      simpa only [ratio,div_one] using h
    have hl (t) (ht : t ≤ T) := (le_div_iff₀ hd).mp (hb' t ht).1
    refine ⟨b*d,mul_pos hb hd,fun t ht => ⟨hl t ht,?_⟩⟩
    rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ t from bot_le) with rfl | ht'
    · rw [leftLim_eq_of_isBot (show IsBot (0:ℝ≥0) from isBot_bot)]
      exact hl _ ht
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht'⟩
    exact ge_of_tendsto (hk.tendsto_nhdsLT_leftLim t)
      (mem_of_superset (self_mem_nhdsWithin (s := Iio t)) fun u h => hl u ((show u < t from h).le.trans ht))
  · intro s hs B hB r hr
    refine le_trans ?_ (Bias.passage hm hn (hc.mono fun _ h => h.isRightContinuous) hs hB hr)
    apply measure_mono
    rintro ω ⟨hb,t,ht,h⟩
    refine ⟨hb,t,ht,?_⟩
    rw [ratio,ratio,← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right hd).mpr h

end Unified.Local16
