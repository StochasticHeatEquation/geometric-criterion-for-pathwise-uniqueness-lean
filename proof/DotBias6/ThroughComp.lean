import DotBias6.ThroughAtoms
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open Unified Unified.Stable Unified.Stable.Laplace Unified.Local16 Unified.Couple Unified.BridgeScale
open SHEClosed.Actual.Tight.Series (MarkedPath)
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} [F.IsComplete P] [F.IsRightContinuous]


variable {Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

theorem weak_compensator_through
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r ≤ T, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    IsProbabilityMeasure Q ∧ ∀ f : ((ℝ≥0 × Ω) × ℝ × ℝ) → ℝ≥0∞,
      Measurable[F.predictable.prod inferInstance] f →
      AEMeasurable (fun ω => ∫⁻ p in before T, f (rearrange (ω,p)) ∂D.N ω) Q ∧
      (∫⁻ ω, ∫⁻ p in before T, f (rearrange (ω,p)) ∂D.N ω ∂Q) =
        ∫⁻ z, ENNReal.ofReal (1 + z.2.2.2 * R z.1 z.2.1 z.2.2.1) * f (rearrange z)
          ∂Q.prod ((intensity a).restrict (before T)) := by
  intro R Z Q
  have hu := regularized_root_l28 ha (hA.measure_lt_top (μ := volume)).ne hξ
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1) hγ.2 hx
  have hv := regularized_root_l28 ha (hA.measure_lt_top (μ := volume)).ne hξ
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1) hγ.2 hy
  have hm := pinAt_martingale (ratio_martingale_l28 hA hx hy hu hv d) T
  have h0 : ∀ᵐ ω ∂P, pinAt Z T 0 ω = 1 := by
    rw [pinAt_eq (show (0:ℝ≥0) ≤ T from bot_le)]
    exact ratio_initial_l28 hx hy hd he
  have hc := ratio_paths_l28 hx hy d
  have hc' : ∀ᵐ ω ∂P, IsCadlag (fun t => pinAt Z T t ω) :=
    hc.mono fun _ h => pinAt_cadlag h T
  unfold Q
  rw [← pinAt_law P Z T]
  refine biased_poisson_compensator (τ := fun _ _ => T) D hm (pinAt_nonneg ho hd)
    h0 hc' (relative_pred_l28 ha hx hy) relative_nonneg
    (fun _ => isStoppingTime_const _ _) (ae_of_all _ fun _ t ht => ⟨0,ht.le⟩) ?_
  intro n
  filter_upwards [relative_jumps_through hξ hγ hx hy ho d,ratio_paths_l28 hx hy 1,hc]
    with ω hj hw hw' p hp' hpos hT _ hleft
  have hk : IsCadlag (massDifference X Y ω) := by simpa only [ratio,div_one] using hw
  have : (𝓝[<] p.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hpos⟩
  rw [pinAt_left _ _ hT hpos hw'] at hleft
  rw [pinAt_eq hT,pinAt_left _ _ hT hpos hw']
  rw [leftLim_eq_of_tendsto (f := fun t => ratio X Y d t ω)
    ((hk.tendsto_nhdsLT_leftLim p.1).div_const d)] at hleft
  exact hj p hp' hpos hT ((div_pos_iff_of_pos_right hd).mp hleft)

theorem qcamp_through
    {hξ : 0 < ξ} {hI : A.OrdConnected} {hB : a.val < 2 → Bornology.IsBounded A}
    {hFull : a.val = 2 → A = univ}
    (hx : MarkedPath D (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : MarkedPath D (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r ≤ T, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    QCamp D Q R T := by
  intro R Z Q
  have ha := hI.measurableSet
  have hx' := L28Jump.of_marked ha hx
  have hy' := L28Jump.of_marked ha hy
  have mc := weak_compensator_through ha (hB a.property.2) hξ hx.range hx' hy' ho hd he
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  haveI : IsProbabilityMeasure Q := mc.1
  have hp := predictable_lift (relative_pred_l28 ha hx' hy')
  have hn (z : Ω × Point) : 0 ≤ tiltB R z := mul_nonneg (relative_nonneg _ _ _) (le_max_right ..)
  refine ⟨hac,mc.1,hp,hn,?_⟩
  intro g hg hz
  let k := fun z : (ℝ≥0 × Ω) × ℝ × ℝ => ENNReal.ofReal (g (z.1.2,z.1.1,z.2))
  have hc := (mc.2 k (Measurable.ennreal_ofReal hg)).2
  have hm : Measurable (weighted R g) := (measurable_const.add hp.measurable).mul hg.measurable
  have he (ω : Ω) : (∫⁻ p, ENNReal.ofReal (weighted R g (ω,p)) ∂intensity a) =
      ∫⁻ p in before T, ENNReal.ofReal (weighted R g (ω,p)) ∂intensity a :=
    remove_before T (fun p ht => by simp [weighted,hz (ω,p) ht]) _
  simp_rw [fun ω => remove_before T (f := fun p => g (ω,p)) (fun p ht => hz (ω,p) ht) (D.N ω),he]
  rw [← lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  refine hc.trans ?_
  apply lintegral_congr_ae
  have hh : ∀ᵐ z ∂Q.prod ((intensity a).restrict (before T)), 0 < z.2.2.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae (pos_z a))
  filter_upwards [hh] with z hz'
  change _ = ENNReal.ofReal ((1+tiltB R z)*g z)
  rw [ENNReal.ofReal_mul (add_nonneg zero_le_one (hn z))]
  simp [R,tiltB, max_eq_left hz'.le,mul_comm,k,rearrange]

#print axioms weak_compensator_through
#print axioms qcamp_through
end DotBias6
