import Unified.Local16.GridBias

/-! A second moment under the biased law at any stopping time. Fatou
is applied after projection on a countable grid, with one common majorant. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real Unified.Tail
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {τ : Ω → ℝ≥0}

theorem grid_real (hτ : (range τ).Countable) (he : ∀ t, MeasurableSet[F t] {ω | τ ω = t})
    {Y : ℝ≥0 → Ω → ℝ} (hy : ∀ t, Measurable (Y t)) :
    Measurable (fun ω => Y (τ ω) ω) := by
  intro U hU
  have h : (fun ω => Y (τ ω) ω) ⁻¹' U =
      ⋃ t ∈ range τ, {ω | τ ω = t} ∩ (Y t ⁻¹' U) := by
    ext ω
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    exact ⟨fun h => ⟨τ ω,mem_range_self ω,rfl,h⟩,by rintro ⟨t,_,ht,h⟩; rwa [ht]⟩
  rw [h]
  exact MeasurableSet.biUnion hτ (fun t _ => (F.le t _ (he t)).inter (hy t hU))

theorem sample_grid (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    ∃ d : ℕ → Ω → ℝ≥0, (∀ n, (range (d n)).Countable) ∧
      (∀ ω, Tendsto (fun n => d n ω) atTop (𝓝[≥] (τ ω))) ∧
      (∀ n t, MeasurableSet[F t] {ω | d n ω = t}) := by
  have hu (t) : MeasurableSet[F t] (univ ∩ {ω | τ ω ≤ t}) := by
    simpa only [univ_inter,WithTop.coe_le_coe] using hτ t
  obtain ⟨d,hd,hle,hlim,he⟩ := grid_exists_of_event hu
  exact ⟨d,hd,fun ω => tendsto_nhdsWithin_iff.mpr
    ⟨hlim ω,Eventually.of_forall fun n => hle n ω⟩,fun n t => by simpa using he n t⟩

theorem log_sample {q : ℝ} (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) (h₀ : ∀ᵐ ω ∂P, Z 0 ω = 1)
    (hq : 1 < q) (hp : (∫⁻ ω, peak (size Z) T ω ^ q ∂P) < ∞)
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    MemLp (fun ω => log (Z (min (τ ω) T) ω)) 2 (Bias.law P Z T) := by
  let Q := Bias.law P Z T
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  obtain ⟨d,hd,hl,he⟩ := sample_grid hτ
  let Y := fun t ω => log (Z (min t T) ω)
  let U := fun n ω => Y (d n ω) ω
  let V := fun ω => Y (τ ω) ω
  have hu (n) : Measurable (U n) :=
    grid_real (hd n) (he n) (Y := Y) (fun _ => ((hm.1 _).measurable.mono (F.le _) le_rfl).log)
  have hlim : ∀ᵐ ω ∂Q, Tendsto (fun n => U n ω) atTop (𝓝 (V ω)) := by
    filter_upwards [Bias.positive hm hn hc h₀ T,hc.filter_mono hac.ae_le] with ω hb hc'
    obtain ⟨b,hb,hl'⟩ := hb
    have hg := log_cadlag (T := T) hc' hb (fun r hr => (hl' r hr).1)
    exact (continuousWithinAt_Ioi_iff_Ici.mp (hg.isRightContinuous _)).tendsto.comp (hl ω)
  have hv : AEStronglyMeasurable V Q :=
    aestronglyMeasurable_of_tendsto_ae _ (fun n => (hu n).aestronglyMeasurable) hlim
  change MemLp V 2 Q
  rw [memLp_two_iff_integrable_sq hv]
  refine ⟨(hv.aemeasurable.pow_const 2).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_ : ℝ))]
  let C := (((q-1)/2)^2)⁻¹
  have hC : 0 ≤ C := by unfold C; positivity
  let H := fun ω => ENNReal.ofReal 4 + ENNReal.ofReal C * peak (size Z) T ω ^ q
  have hf : (∫⁻ ω, H ω ∂P) < ∞ := by
    unfold H
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp⟩
  have hg : Measurable (fun x : ℝ => ENNReal.ofReal ((log x)^2)) := by fun_prop
  have hm' (n) := (hu n).pow_const 2 |>.ennreal_ofReal
  refine lt_of_le_of_lt (le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le (μ := Q)
    (u := atTop) hm').trans ((liminf_le_limsup).trans (limsup_le_of_le
      (h := Eventually.of_forall fun n => ?_))))) hf
  · filter_upwards [hlim] with ω h
    exact (ENNReal.tendsto_ofReal (h.pow 2)).liminf_eq.symm.le
  · refine (grid_bias hm hn (hd n) (he n) hg T).2.trans_le (lintegral_mono_ae ?_)
    filter_upwards [hn] with ω hw
    let s := min (d n ω) T
    have hb : ENNReal.ofReal (Z s ω) ≤ peak (size Z) T ω := by
      have h : size Z s ω ≤ peak (size Z) T ω :=
        le_iSup_of_le s (le_iSup_of_le (min_le_right ..) le_rfl)
      simpa only [size,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (hw s)] using h
    have h := ENNReal.ofReal_le_ofReal (log_square_power (hw s) hq)
    change ENNReal.ofReal _ ≤ ENNReal.ofReal (4 + C * Z s ω ^ q) at h
    rw [ENNReal.ofReal_mul (hw s),ENNReal.ofReal_add (by norm_num)
      (mul_nonneg hC (Real.rpow_nonneg (hw s) _)),ENNReal.ofReal_mul hC,
      ← ENNReal.ofReal_rpow_of_nonneg (hw s) (zero_lt_one.trans hq).le] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_right
      (ENNReal.rpow_le_rpow hb (zero_lt_one.trans hq).le) _))

end Unified.Local16
