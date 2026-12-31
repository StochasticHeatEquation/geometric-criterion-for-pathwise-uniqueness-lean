import L10A2.Apply

/-! A finite positive density source in the actual nonnegative-time coordinates. No pathwise uniform bound or expected total mass is imposed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory11.BandClosure.A2
open Unified Unified.Theory10 Unified.Theory07.Killing
set_option maxHeartbeats 800000

variable {D E : Dom} {q : Pt} {r t B : ℝ} {T : ℝ≥0}
    {φ : ℝ → ℝ} {f g u v b : Pt → ℝ} {M N : Measure Pt}

variable {S : ℝ≥0} {Ω : Type*} {g₁ g₂ : ℝ≥0 × ℝ → ℝ}

def densityInput (T : ℝ≥0) (h : ℝ≥0 × ℝ → ℝ) : Measure Pt :=
  ((box T univ).withDensity (fun z => ENNReal.ofReal (h z))).map liftPoint

theorem density_finite (hi : Integrable g₁ (box T univ)) :
    IsFiniteMeasure (densityInput T g₁) := by
  have : IsFiniteMeasure ((box T univ).withDensity (fun z => ENNReal.ofReal (g₁ z))) :=
    isFiniteMeasure_withDensity hi.lintegral_lt_top.ne
  unfold densityInput
  infer_instance

theorem density_le (h : ∀ᵐ z ∂box T univ, g₁ z ≤ g₂ z) :
    densityInput T g₁ ≤ densityInput T g₂ := by
  have he : (box T univ).withDensity (fun z => ENNReal.ofReal (g₁ z)) ≤
      (box T univ).withDensity (fun z => ENNReal.ofReal (g₂ z)) :=
    withDensity_mono (h.mono fun _ hz => ENNReal.ofReal_le_ofReal hz)
  apply Measure.le_iff.mpr
  intro s hs
  rw [densityInput,densityInput,Measure.map_apply lift_meas hs,Measure.map_apply lift_meas hs]
  exact he _

theorem density_integral (hm : Measurable g₁) (hn : ∀ᵐ z ∂box T univ, 0 ≤ g₁ z)
    (hf : Measurable f) :
    (∫ p, f p ∂densityInput T g₁) = ∫ z, g₁ z * f (liftPoint z) ∂box T univ := by
  rw [densityInput,integral_map lift_meas.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hn] with z hz
  rw [ENNReal.toReal_ofReal hz,smul_eq_mul]

theorem prefix_box (hS : S ≤ T) (w : ℝ≥0 × ℝ → ℝ)
    (hz : ∀ p, S < p.1 → w p = 0) :
    (∫ p, w p ∂box T univ) = ∫ p, w p ∂box S univ := by
  have hs : Ioc (0:ℝ≥0) S ×ˢ (univ : Set ℝ) ⊆ Ioc 0 T ×ˢ univ :=
    Set.prod_mono (Ioc_subset_Ioc_right hS) Subset.rfl
  unfold box
  rw [← Measure.restrict_restrict_of_subset hs,
    ← integral_indicator (s := Ioc (0:ℝ≥0) S ×ˢ (univ : Set ℝ)) (measurableSet_Ioc.prod MeasurableSet.univ)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
  by_cases h : p.1 ≤ S
  · exact (indicator_of_mem (show p ∈ Ioc (0:ℝ≥0) S ×ˢ (univ : Set ℝ) from
      ⟨⟨hp.1.1,h⟩,trivial⟩) w).symm
  rw [indicator_of_notMem (show p ∉ Ioc (0:ℝ≥0) S ×ˢ (univ : Set ℝ)
    from fun e => h e.1.2)]
  exact hz p (lt_of_not_ge h)

theorem density_trace (D : Dom) (hS : S ≤ T) (hm : Measurable g₁)
    (hn : ∀ᵐ z ∂box T univ, 0 ≤ g₁ z) (hf : BTest φ) :
    (∫ p, trace D S φ p ∂densityInput T g₁) =
      ∫ z, g₁ z * endpoint D S φ z ∂box S univ := by
  rw [density_integral hm hn (trace_bt D S hf).1]
  refine (prefix_box hS _ ?_).trans ?_
  · intro p hp
    change g₁ p * trace D S φ ((p.1:ℝ),p.2) = 0
    rw [trace_pulse,ite_eq_right hp.not_ge,mul_zero]
  apply integral_congr_ae
  filter_upwards [box_strict S] with p hp
  change g₁ p * trace D S φ ((p.1:ℝ),p.2) = _
  rw [trace_pulse,ite_eq_left hp.le]

theorem density_start (D : Dom) (hm : Measurable g₁)
    (hn : ∀ᵐ z ∂box T univ, 0 ≤ g₁ z) {p : Pt} (hp : p.1 ∈ Ioc (0:ℝ) (T:ℝ)) :
    start D 0 (densityInput T g₁) p =
      ∫ z, g₁ z * row D (p.1-z.1,z.2) p.2 ∂box p.1.toNNReal univ := by
  have ht : p.1.toNNReal ≤ T := by
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ hp.1.le]
    exact hp.2
  have he (z : ℝ≥0 × ℝ) : z.1 < p.1.toNNReal ↔ (z.1:ℝ) < p.1 := by
    rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hp.1.le]
  have hm' : Measurable (fun q => k D 0 q p) :=
    (k_meas D 0).comp (measurable_id.prodMk measurable_const)
  rw [start,density_integral hm hn hm']
  refine (prefix_box ht _ ?_).trans ?_
  · intro z hz
    have h : ¬ (z.1:ℝ) < p.1 := fun h => hz.not_gt ((he z).mpr h)
    change g₁ z * k D 0 ((z.1:ℝ),z.2) p = 0
    simp [k,h]
  apply integral_congr_ae
  filter_upwards [box_strict p.1.toNNReal] with z hz
  have h : 0 ≤ (z.1:ℝ) ∧ (z.1:ℝ) < p.1 := ⟨z.1.coe_nonneg,(he z).mp hz⟩
  change g₁ z * k D 0 ((z.1:ℝ),z.2) p = _
  simp only [k,ite_eq_left h,neg_zero,zero_mul,Real.exp_zero,one_mul]

def source : Dom → (Ω × ℝ≥0 × ℝ → ℝ) → Ω → Pt → ℝ
  | none => sourceFlow
  | some V => V.source Wiener

theorem source_identify (D : Dom) (q : Ω × ℝ≥0 × ℝ → ℝ) (ω : Ω)
    (hm : Measurable (fun z => q (ω,z))) (hn : ∀ᵐ z ∂box T univ, 0 ≤ q (ω,z)) :
    start D 0 (densityInput T (fun z => q (ω,z))) =ᵐ[strip T] source D q ω ∧
    ∀ S ≤ T, ∀ φ : ℝ → ℝ, BTest φ →
      (∫ p, trace D S φ p ∂densityInput T (fun z => q (ω,z))) =
      sourceRead S (endpoint D S φ) q ω := by
  refine ⟨?_,fun _ hS _ hf => density_trace D hS hm hn hf⟩
  have ht : ∀ᵐ p ∂strip T, p.1 ∈ Ioc (0:ℝ) (T:ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht] with p hp
  cases D with
  | none => exact density_start none hm hn hp
  | some V => exact density_start (some V) hm hn hp

theorem source_path [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {P : Measure Ω}
    (D : Dom) {q : Ω × ℝ≥0 × ℝ → ℝ} (hq : Density F P T q)
    (hn : ∀ᵐ ω ∂P, ∀ᵐ z ∂box T univ, 0 ≤ q (ω,z)) :
    ∀ᵐ ω ∂P, IsFiniteMeasure (densityInput T (fun z => q (ω,z))) ∧
      start D 0 (densityInput T (fun z => q (ω,z))) =ᵐ[strip T] source D q ω ∧
      ∀ S ≤ T, ∀ φ : ℝ → ℝ, BTest φ →
        (∫ p, trace D S φ p ∂densityInput T (fun z => q (ω,z))) =
          sourceRead S (endpoint D S φ) q ω := by
  filter_upwards [hq.mass,hn] with ω hi hn'
  exact ⟨density_finite hi,source_identify D q ω (hq.meas.comp measurable_prodMk_left) hn'⟩

end Unified.Theory11.BandClosure.A2
end
