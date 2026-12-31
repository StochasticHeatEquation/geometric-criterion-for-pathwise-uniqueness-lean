import Unified.Theory12.HeatAbsorbedProfileLocal
import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import Mathlib.MeasureTheory.Integral.Prod

/-! Compact spatial uniformity for the first moment of the physical noise.
The only estimate from the stochastic part is the pointwise conditional one.
The time supremum is outside both integrals. -/
open MeasureTheory Set Filter Topology SheTheorem
open Unified.Theory12 Unified.Theory12.HAP
open scoped NNReal ENNReal
noncomputable section

namespace Group13.Absorbing

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Set ℝ} {t δ B M k γ : ℝ} {C : ℝ≥0∞} {g η : Ω → ℝ → ℝ}

/-- The constants have no dependence on the start or the retained set. -/
def localRate (I : Set ℝ) (C : ℝ≥0∞) (B M k γ δ : ℝ) :=
  C * (ENNReal.ofReal (δ^k) * volume I + ENNReal.ofReal (δ^(k*(1-γ))) *
    (volume I + ENNReal.ofReal (B*M)))

theorem localRate_zero (hI : IsCompact I) (hC : C ≠ ∞) (B M : ℝ)
    (hk : 0 < k) (hγ : γ < 1) :
    Tendsto (localRate I C B M k γ) (𝓝[>] 0) (𝓝 0) := by
  have ha : 0 < k*(1-γ) := mul_pos hk (sub_pos.mpr hγ)
  have hb : volume I + ENNReal.ofReal (B*M) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hI.measure_lt_top.ne, ENNReal.ofReal_ne_top⟩
  have hc : Continuous (localRate I C B M k γ) :=
    (ENNReal.continuous_const_mul hC).comp
      (((ENNReal.continuous_mul_const hI.measure_lt_top.ne).comp
        (ENNReal.continuous_ofReal.comp (Real.continuous_rpow_const hk.le))).add
       ((ENNReal.continuous_mul_const hb).comp
        (ENNReal.continuous_ofReal.comp (Real.continuous_rpow_const ha.le))))
  simpa only [localRate, Real.zero_rpow hk.ne', Real.zero_rpow ha.ne',
    ENNReal.ofReal_zero, zero_mul, add_zero, mul_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) (hc.tendsto 0))

def noiseProfile (k γ t z : ℝ) := ENNReal.ofReal (t^k + t^(k*(1-γ)) * z^γ)

theorem profile_majorant (hk : 0 < k) (hg : 0 ≤ γ) (hγ : γ < 1)
    (ht : t ∈ Ioc (0:ℝ) δ) {z : ℝ} (hz : 0 ≤ z) :
    noiseProfile k γ t z ≤ ENNReal.ofReal (δ^k) +
      ENNReal.ofReal (δ^(k*(1-γ))) * (1 + ENNReal.ofReal z) := by
  have ha : 0 < k*(1-γ) := mul_pos hk (sub_pos.mpr hγ)
  have hd : 0 ≤ δ := ht.1.le.trans ht.2
  have hb : z^γ ≤ 1+z := by
    rcases le_total z 1 with hl|hl
    · exact (Real.rpow_le_one hz hl hg).trans (le_add_of_nonneg_right hz)
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hl hγ.le
  unfold noiseProfile
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hz,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hd _),
    ← ENNReal.ofReal_add (Real.rpow_nonneg hd _) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (add_le_add
    (Real.rpow_le_rpow ht.1.le ht.2 hk.le)
    (mul_le_mul (Real.rpow_le_rpow ht.1.le ht.2 ha.le) hb
      (Real.rpow_nonneg hz _) (Real.rpow_nonneg hd _)))

theorem profile_local (hk : 0 < k) (hg : 0 ≤ γ) (hγ : γ < 1)
    (ht : t ∈ Ioc (0:ℝ) δ) {v : ℝ → ℝ}
    (hv : Integrable v) (hp : 0 ≤ᵐ[volume] v) (hb : (∫ x in I, v x) ≤ B*M) :
    (∫⁻ x in I, C * noiseProfile k γ t (v x)) ≤ localRate I C B M k γ δ := by
  have hn : ∀ᵐ x ∂volume.restrict I, 0 ≤ v x := ae_restrict_of_ae hp
  have hi : AEMeasurable (fun x => noiseProfile k γ t (v x)) (volume.restrict I) :=
    (aemeasurable_const.add (aemeasurable_const.mul
      (hv.restrict.aestronglyMeasurable.aemeasurable.pow_const γ))).ennreal_ofReal
  rw [lintegral_const_mul'' _ hi, localRate]
  apply mul_le_mul_right
  calc
    _ ≤ ∫⁻ x in I, ENNReal.ofReal (δ^k) +
          ENNReal.ofReal (δ^(k*(1-γ))) * (1 + ENNReal.ofReal (v x)) := by
      apply lintegral_mono_ae
      filter_upwards [hn] with x hx using profile_majorant hk hg hγ ht hx
    _ ≤ _ := by
      rw [lintegral_add_left measurable_const, setLIntegral_const,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left measurable_const, setLIntegral_const, one_mul,
        ← ofReal_integral_eq_lintegral_ofReal hv.restrict hn]
      exact add_le_add le_rfl (mul_le_mul_right (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hb)) _)

theorem spatial_swap {v : Ω → ℝ → ℝ} (hη : Measurable (Function.uncurry η))
    (hv : Measurable (Function.uncurry v))
    (hk : 0 < k) (hg : 0 ≤ γ) (hγ : γ < 1) (ht : t ∈ Ioc (0:ℝ) δ)
    (hm : ∀ᵐ w ∂P, Integrable (v w) ∧ 0 ≤ᵐ[volume] v w ∧ (∫ x in I, v w x) ≤ B*M)
    (h : ∀ x, (∫⁻ w, ‖η w x‖ₑ ∂P) ≤ ∫⁻ w, C * noiseProfile k γ t (v w x) ∂P) :
    (∫⁻ w, (∫⁻ x in I, ‖η w x‖ₑ) ∂P) ≤ localRate I C B M k γ δ := by
  have hd : Measurable (fun p : Ω × ℝ => C * noiseProfile k γ t (v p.1 p.2)) :=
    measurable_const.mul (measurable_const.add
      (measurable_const.mul (hv.pow_const γ))).ennreal_ofReal
  rw [lintegral_lintegral_swap hη.eNorm.aemeasurable]
  refine (lintegral_mono (μ := volume.restrict I) h).trans ?_
  rw [← lintegral_lintegral_swap hd.aemeasurable]
  refine le_trans (b := ∫⁻ _w, localRate I C B M k γ δ ∂P) ?_ (by simp)
  apply lintegral_mono_ae
  filter_upwards [hm] with w hw
  exact profile_local hk hg hγ ht hw.1 hw.2.1 hw.2.2

theorem heat_nonneg_start {v : ℝ → ℝ} (hp : 0 ≤ᵐ[volume] v) (ht : 0 < t) (x : ℝ) :
    0 ≤ heat t v x := by
  rw [heat,ite_eq_right ht.ne']
  apply integral_nonneg_of_ae
  filter_upwards [hp] with y hy
  exact mul_nonneg (heatKernel_nonneg _ _) hy

theorem random_heat_meas (h : Measurable (Function.uncurry g)) (ht : 0 < t) :
    Measurable (Function.uncurry (fun w x => heat t (g w) x)) := by
  have hp : Measurable (fun p : (Ω × ℝ) × ℝ => heatKernel t (p.1.2-p.2) * g p.1.1 p.2) :=
    ((continuous_heatKernel ht).measurable.comp (measurable_fst.snd.sub measurable_snd)).mul
      (h.comp (measurable_fst.fst.prodMk measurable_snd))
  simp only [Function.uncurry, heat, ite_eq_right ht.ne']
  exact hp.stronglyMeasurable.integral_prod_right'.measurable

/-- One modulus for every initial density, law and jointly measurable
version. Initial measurability is only needed through its joint ambient
version here. No uniform null set over all x or t is postulated. -/
theorem compact_uniform (hI : IsCompact I) (M : ℝ) (hC : C ≠ ∞)
    (hk : 0 < k) (hg : 0 ≤ γ) (hγ : γ < 1) :
    ∃ B > (0:ℝ), Tendsto (localRate I C B M k γ) (𝓝[>] 0) (𝓝 0) ∧
      ∀ {Ξ : Type*} [mΞ : MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
        (m₀ : MeasurableSpace Ξ), m₀ ≤ mΞ →
      ∀ (g : Ξ → ℝ → ℝ) (η : ℝ → Ξ → ℝ → ℝ),
        Measurable (Function.uncurry g) →
        (∀ᵐ w ∂P, Integrable (g w) ∧ 0 ≤ᵐ[volume] g w ∧ mass128 (g w) ≤ M) →
        (∀ t > 0, Measurable (Function.uncurry (η t))) →
        (∀ t > 0, ∀ x, P⁻[fun w => ‖η t w x‖ₑ | m₀] ≤ᵐ[P]
          fun w => C * noiseProfile k γ t (heat t (g w) x)) →
        ∀ δ ∈ Ioc (0:ℝ) (1/2),
          (⨆ t ∈ Ioc (0:ℝ) δ, ∫⁻ w, (∫⁻ x in I, ‖η t w x‖ₑ) ∂P) ≤
            localRate I C B M k γ δ := by
  obtain ⟨B,hB,hb⟩ := d_heat_local_mass hI
  refine ⟨B,hB,localRate_zero hI hC B M hk hγ,?_⟩
  intro Ξ mΞ P _ m₀ h₀ g η hm hp hη h δ hd
  apply iSup₂_le
  intro t ht
  have hprod : m₀.prod (borel ℝ) ≤ mΞ.prod (borel ℝ) :=
    MeasurableSpace.prod_mono h₀ le_rfl
  have hη' : Measurable[mΞ.prod (borel ℝ)] (Function.uncurry (η t)) :=
    (hη t ht.1).mono hprod le_rfl
  have hm' : Measurable[mΞ.prod (borel ℝ)] (Function.uncurry g) :=
    hm.mono hprod le_rfl
  refine @spatial_swap Ξ mΞ P _ I t δ B M k γ C (η t) (fun w x => heat t (g w) x)
    hη' (random_heat_meas (m := mΞ) hm' ht.1) hk hg hγ ht ?_ ?_
  · filter_upwards [hp] with w hw
    refine ⟨heat_int hw.1 ht.1.le, ae_of_all _ (heat_nonneg_start hw.2.1 ht.1), ?_⟩
    exact (hb _ hw.1 hw.2.1 t ⟨ht.1,ht.2.trans hd.2⟩).trans
      (mul_le_mul_of_nonneg_left hw.2.2 hB.le)
  · intro x
    rw [← lintegral_condLExp h₀ P (fun w => ‖η t w x‖ₑ)]
    exact lintegral_mono_ae (h t ht.1 x)

end Group13.Absorbing

set_option pp.explicit true in
#check @Group13.Absorbing.compact_uniform
#check @Group13.Absorbing.spatial_swap
#check @Group13.Absorbing.random_heat_meas
#print axioms Group13.Absorbing.profile_majorant
#print axioms Group13.Absorbing.profile_local
#print axioms Group13.Absorbing.heat_nonneg_start
#print axioms Group13.Absorbing.random_heat_meas
#print axioms Group13.Absorbing.localRate_zero
#print axioms Group13.Absorbing.spatial_swap
#print axioms Group13.Absorbing.compact_uniform
