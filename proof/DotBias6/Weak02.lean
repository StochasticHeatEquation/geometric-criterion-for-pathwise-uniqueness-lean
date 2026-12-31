import DotBias6.Weak01

/- Unified/Local16/Single.lean at 710c9d1, SHA256 c5ff2b59ee627deb69e207e16c60b99acc142cc3c5a38b9d28f841e994eff436 -/
section
open MeasureTheory Set Filter Topology SheTheorem Unified.Stable Unified.Couple
  Unified.Couple.Lip Unified.Conv
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Single

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ} {T : ℝ≥0} {τ : Ω → WithTop ℝ≥0}

theorem single_estimate_l28 [F.IsComplete P] [F.IsRightContinuous]
    (hb : Coefficient (shifted A ξ γ) A (γ * ξ ^ (γ - 1)))
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hτ : IsStoppingTime F τ)
    (hf : ∀ᵐ ω ∂P, Tail.clock a.val 0 T (Lip.driver (shifted A ξ γ) T τ u 0) ω ≠ ∞) :
    (∫⁻ ω, error τ u 0 T ω ∂P) ≤ ‖init T μ‖ₑ +
      stableK a * ∫⁻ ω, Tail.clock a.val 0 T (Lip.driver (shifted A ξ γ) T τ u 0) ω ^ (1/a.val) ∂P := by
  obtain ⟨M,hM,hu⟩ := hx.mild hb.meas hb.nonneg T
  have hp := driver_pred hτ hb hx.paths.predictable (zero_pred F) T
  obtain ⟨L,hL⟩ := Tail.jump_exists basis D hp MeasurableSet.univ hf
  have hN : Tail.Jump basis D (kernel (shifted A ξ γ) T (0 : Paths.Field Ω))
      0 T univ (fun _ _ => 0) := by rw [zero_kernel]; exact zero_jump D T
  have hK : ∀ᵐ ω ∂P, Tail.clock a.val 0 T (kernel (shifted A ξ γ) T (0 : Paths.Field Ω)) ω ≠ ∞ := by
    rw [zero_kernel]
    simp [Tail.clock,ENNReal.zero_rpow_of_pos (zero_lt_one.trans a.property.1)]
  have he := stopped_le hτ (diff_pred hx.paths.predictable (zero_pred F)) hu
    (fun t _ x hx' => jump_before hτ
      (integrand_pred (amp_pred hb.meas hx.paths.predictable) T 1)
      (integrand_pred (amp_pred hb.meas (zero_pred F)) T 1) hp
      (hx.conv_clock hb.meas hb.nonneg T) hK hf
      hM hN hL x (driver_inner _ T τ u 0 x) (kernel_late _ u 0 hx')) hL.zero
  refine (lintegral_mono_ae he).trans ?_
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  apply add_le_add_right
  simpa only [stableK,Measure.restrict_univ,ENNReal.rpow_one] using
    hL.moment hp MeasurableSet.univ (G := univ) MeasurableSet.univ (q := 1) le_rfl a.property.1

end Unified.Local16.Single
end
end

/- Unified/Local16/Energy.lean at 710c9d1, SHA256 15fc8ab0a7eb66f57399eab518417f911cb5ee74760df0a38a0700e33a4e5d7f -/
section
open MeasureTheory Set Filter Topology SheTheorem Unified.Stable Unified.Couple
  Unified.Couple.Lip Unified.Conv
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Single

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ} {T : ℝ≥0} {τ : Ω → WithTop ℝ≥0}

variable [F.IsComplete P] [F.IsRightContinuous]

theorem energy_bound_uniform_l28 (ha : MeasurableSet A) (hV : volume A ≠ ∞) (hξ : 0 < ξ)
    (hγ : 0 < γ) (hg : γ < 1) (hx : L28Jump D (shifted A ξ γ) μ X u)
    (T : ℝ≥0) (n : ℕ) :
    (∫⁻ ω, error (energyStop (diff u 0) n) u 0 T ω ∂P) ≤
      2 * ‖init T μ‖ₑ + allowance (2 * energyK a γ A T) γ := by
  let τ := energyStop (diff u 0) n
  have hα := zero_lt_one.trans a.property.1
  have hb := shifted_coeff ha hξ hγ.le hg.le
  have hp := diff_pred hx.paths.predictable (zero_pred F)
  have hτ : IsStoppingTime F τ := hp.isStoppingTime_energyStop n
  have hfin := clock_finite hα a.property.2.le (Or.inr hV) hb hx.paths.predictable (zero_pred F) T n
  refine absorb (energyK_ne a hV hγ hg.le T) hγ.le hg (error_finite hp n T) ?_
  refine (single_estimate_l28 hb hx hτ (ae_of_all _ hfin)).trans ?_
  unfold energyK
  rw [mul_assoc]
  apply add_le_add_right
  apply mul_le_mul_right
  have hf := factor_finite (mul_pos hα hγ)
    ((mul_le_of_le_one_right hα.le hg.le).trans a.property.2.le) (Or.inr hV) T
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hγ.le hf))]
  exact lintegral_mono (conv_sublinear a ha hξ hγ hg.le hx.paths.predictable hτ T)

theorem energy_finite_l28 (ha : MeasurableSet A) (hV : volume A ≠ ∞) (hξ : 0 < ξ)
    (hγ : 0 < γ) (hg : γ < 1) (hx : L28Jump D (shifted A ξ γ) μ X u)
    (T : ℝ≥0) :
    (∫⁻ ω, eLpNorm (slice (diff u 0) ω) 2 (Clock.spaceTime T) ∂P) < ∞ := by
  have hb := shifted_coeff ha hξ hγ.le hg.le
  obtain ⟨M,_,hu⟩ := hx.mild hb.meas hb.nonneg T
  have hp := diff_pred hx.paths.predictable (zero_pred F)
  have hm (n : ℕ) := error_meas (hp.isStoppingTime_energyStop n) hp T
  have hfin : 2 * ‖init T μ‖ₑ + allowance (2 * energyK a γ A T) γ < ∞ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) (lt_top_iff_ne_top.mpr eNorm_ne_top),
      lt_top_iff_ne_top.mpr (allowance_finite (ENNReal.mul_ne_top (by norm_num)
        (energyK_ne a hV hγ hg.le T)) hγ.le hg)⟩
  refine lt_of_le_of_lt (le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le (u := atTop) hm).trans
    ((liminf_le_limsup).trans (limsup_le_of_le (h := Eventually.of_forall
      (energy_bound_uniform_l28 ha hV hξ hγ hg hx T)))))) hfin
  filter_upwards [hu] with ω hw
  have he : MemLp (slice (diff u 0) ω) 2 (Clock.spaceTime T) := by
    rw [spaceTime_eq]
    refine (hw.1.restrict _).ae_eq ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p h
    simp [field,indicator_of_mem h,slice,diff]
  have hz := he.eLpNorm_lt_top
  rw [norm_energy hp] at hz
  have ht : pathEnergy (diff u 0) T ω ≠ ∞ := by
    intro hh
    rw [hh,ENNReal.top_rpow_of_pos (by norm_num)] at hz
    exact lt_irrefl _ hz
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt ht
  refine le_liminf_of_le (h := ?_)
  filter_upwards [eventually_ge_atTop n] with j hj
  have hs : (T : WithTop ℝ≥0) ≤ energyStop (diff u 0) j ω := by
    rw [← not_lt,energyStop_lt_iff]
    rintro ⟨s,hst,hl⟩
    exact hn.not_ge ((Nat.cast_le.mpr hj).trans (hl.le.trans (pathEnergy_mono _ _ hst.le)))
  refine le_of_eq (eLpNorm_congr_ae ?_)
  rw [spaceTime_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p h
  have h₁ := Real.toNNReal_pos.mpr h.1
  have h₂ := (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr h.2)).trans hs
  simp only [slice,stopField,ite_eq_left (And.intro h₁ h₂)]

end Unified.Local16.Single
end
end

/- Unified/Local16/RegularRoot.lean at 710c9d1, SHA256 ba16f4b29ead5479d778deb47e0f0e6670ee65ead2f72b70c8b63f6bbdcf5018 -/
section
open MeasureTheory Set Filter Topology SheTheorem Unified.Stable Unified.Couple
  Unified.Couple.Lip Unified.Conv
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ} {T : ℝ≥0}

theorem regularized_root_l28 [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hV : volume A ≠ ∞) (hξ : 0 < ξ)
    (hγ : 0 < γ) (hg : γ < 1) (hx : L28Jump D (shifted A ξ γ) μ X u) :
    RootBound a P A ξ γ u := by
  intro T
  let R := fun ω => eLpNorm (slice (diff u 0) ω) 2 (Clock.spaceTime T)
  have he : (∫⁻ ω, R ω ∂P) < ∞ := Single.energy_finite_l28 ha hV hξ hγ hg hx T
  have hr : (∫⁻ ω, R ω ^ γ ∂P) < ∞ := by
    have h (ω) : R ω ^ γ ≤ 1 + R ω := by
      rcases le_total (R ω) 1 with h|h
      · exact (ENNReal.rpow_le_one h hγ.le).trans le_self_add
      · exact (ENNReal.rpow_le_rpow_of_exponent_le h hg.le).trans
          (by rw [ENNReal.rpow_one]; exact le_add_self)
    refine lt_of_le_of_lt (lintegral_mono h) ?_
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,one_mul]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,he⟩
  have hα := zero_lt_one.trans a.property.1
  have hf := ENNReal.rpow_lt_top_of_nonneg hγ.le (factor_finite (mul_pos hα hγ)
    ((mul_le_of_le_one_right hα.le hg.le).trans a.property.2.le) (Or.inr hV) T)
  refine lt_of_le_of_lt (lintegral_mono
    (scalar_power_clock a ha hξ hγ hg.le hx.paths.predictable T)) ?_
  rw [lintegral_const_mul' _ _ hf.ne]
  exact ENNReal.mul_lt_top hf hr

end Unified.Local16
end
end

/- Unified/Local16/Constant.lean at 710c9d1, SHA256 427e0e67f308c7a3df3cd099b6a458d1102d07400b805c5b55c6a7ac11fc5bb2 -/
section
open MeasureTheory Set Filter Topology Unified.Stable Unified.Gaussian Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ}

theorem constant_equation_l28 [F.IsComplete P] (hA : Bornology.IsBounded A)
    (h : L28Jump D (shifted A ξ γ) μ X u) :
    Compensated D (markTest (shifted A ξ γ) u (fun _ => 1)) (massNoise X μ) := by
  choose I hi hd using fun n => h.equation _ (Clock.test_smooth n)
  have he := shifted_test_eventually hA ξ γ u
  obtain ⟨n,hn⟩ := he.exists
  have hi' : Compensated D (markTest (shifted A ξ γ) u (fun _ => 1)) (I n) := hn ▸ hi n
  have hu (j : ℕ) : ∀ᵐ ω ∂P, markTest (shifted A ξ γ) u (Clock.test j) =
      markTest (shifted A ξ γ) u (fun _ => 1) → ∀ t, I j t ω = I n t ω := by
    by_cases he' : markTest (shifted A ξ γ) u (Clock.test j) =
        markTest (shifted A ξ γ) u (fun _ => 1)
    · have hj : Compensated D (markTest (shifted A ξ γ) u (fun _ => 1)) (I j) := he' ▸ hi j
      exact (hj.unique hi').mono fun _ hω _ => hω
    · exact ae_of_all _ fun _ heq => (he' heq).elim
  have hpath : ∀ᵐ ω ∂P, ∀ t, massNoise X μ t ω = I n t ω := by
    filter_upwards [h.paths.cadlag, ae_all_iff.mpr hd, ae_all_iff.mpr hu] with ω hx hw hv
    intro t
    have hl := ((pair_limit μ).add ((drift_limit hx t).const_mul (1/2 : ℝ))).add
      (tendsto_const_nhds (x := I n t ω))
    rw [mul_zero, add_zero] at hl
    apply sub_eq_iff_eq_add'.mpr
    refine tendsto_nhds_unique_of_eventuallyEq (pair_limit (X t ω)) hl ?_
    filter_upwards [he] with j hj
    exact ((hw j).2 t).2.2.2.trans (congrArg (_ + ·) (hv j hj t))
  obtain ⟨g,v,hg,hm,hv,ho,L,J,hc,hl,hj⟩ := hi'
  exact ⟨g,v,hg,hm,hv,ho,L,J,hc,hl,(hpath.and hj).mono fun _ hω t =>
    (hω.1 t).trans (hω.2 t)⟩

end Unified.Local16
end
end

/- Unified/Local16/Gap.lean at 710c9d1, SHA256 4a0603b019898392d35e0bc2ed12d1fc29aa54e103dd7a422c995997a3a9cba4 -/
section
open MeasureTheory Set Filter Topology Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ}

theorem gap_equation_l28 [F.IsComplete P] [F.IsRightContinuous] (hA : Bornology.IsBounded A)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v) :
    Compensated D (gapMark A ξ γ u v) (gapNoise X Y μ ν) := by
  have hg : gapMark A ξ γ u v = markTest (shifted A ξ γ) u (fun _ => 1) -
      markTest (shifted A ξ γ) v (fun _ => 1) := by
    funext z
    simp only [gapMark,regularGap,markTest,testField,Pi.sub_apply,one_mul,sub_mul]
  have he : gapNoise X Y μ ν = massNoise X μ - massNoise Y ν := by
    funext t ω
    simp only [gapNoise,massDifference,massNoise,Pi.sub_apply]
    ring
  rw [hg,he]
  exact (constant_equation_l28 hA hx).sub (constant_equation_l28 hA hy)

theorem gap_clock_l28 [F.IsComplete P] [F.IsRightContinuous] (hA : Bornology.IsBounded A)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      (∫⁻ s in Ioc 0 T, ∫⁻ y, ‖regularGap A ξ γ u v ω s y‖ₑ ^ a.val
        ∂volume ∂((volume : Measure ℝ).comap NNReal.toReal)) < ∞ := by
  have hi := gap_equation_l28 hA hx hy
  have hm (ω) := hi.predictable.measurable.comp (measurable_prodMk_left (x := ω))
  have h := (localCost_iff_amplitude (H := regularGap A ξ γ u v) a hm).mp hi.localCost
  filter_upwards [ae_all_iff.mpr fun n : ℕ => h (n : ℝ≥0)] with ω hw
  intro T
  obtain ⟨n,hn⟩ := exists_nat_gt T
  exact lt_of_le_of_lt (lintegral_mono_set (Ioc_subset_Ioc_right hn.le)) (hw n)

end Unified.Local16
end
end

/- Unified/Local16/Mass.lean at 710c9d1, SHA256 f5ab7f116df46399c9f3aa24aca9da14bf553273300ef40d061c2be78594cb19 -/
section
open MeasureTheory Set Filter Topology Unified.Stable Unified.Gaussian Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {b : ℝ → ℝ → ℝ} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}

variable [F.IsComplete P]

theorem tested_jump_l28 (h : L28Jump D b μ X u) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      pair (X t ω) (Clock.test n) -
        pair (Function.leftLim (fun r => X r ω) t) (Clock.test n) =
      ∫ p in fibre t, markTest b u (Clock.test n) (ω,p) ∂D.N ω := by
  obtain ⟨I,hi,hd⟩ := h.equation _ (Clock.test_smooth n)
  filter_upwards [h.paths.cadlag, hd, compensated_fibre hi] with ω hx hw hj
  intro t ht
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hp := FiniteMeasure.tendsto_integral_of_continuous_of_norm_le 1
    (Clock.test_smooth n).1.continuous (test_norm n) (hx.tendsto_nhdsLT_leftLim t)
  let v := fun r : ℝ≥0 => ∫ s in Ioc (0:ℝ) r, drift X (Clock.test n) ω s
  have hv : Tendsto v (𝓝[<] t) (𝓝 (v t)) := primitive_cont (hw.2 t).2.2.1
  have hl := (tendsto_const_nhds (x := pair (X t ω) (Clock.test n))).sub hp
  have hr := (((tendsto_const_nhds (x := v t)).sub hv).const_mul (1/2 : ℝ)).add (hj t ht)
  rw [sub_self, mul_zero, zero_add] at hr
  refine tendsto_nhds_unique_of_eventuallyEq hl hr (Eventually.of_forall fun r => ?_)
  change pair (X t ω) (Clock.test n) - pair (X r ω) (Clock.test n) =
    (1/2 : ℝ) * (v t - v r) + (I t ω - I r ω)
  rw [(hw.2 t).2.2.2, (hw.2 r).2.2.2]
  unfold v
  ring

theorem mass_jumps_l28 (h : L28Jump D b μ X u) :
    ∀ᵐ ω ∂P, (∀ p : Point, D.N ω {p} ≠ 0 → 0 < p.1 →
      massJump X ω p.1 = p.2.2 * b p.2.1 (u p.1 ω p.2.1)) ∧
      (∀ t : ℝ≥0, 0 < t → (∀ p : Point, p.1 = t → D.N ω {p} = 0) →
        massJump X ω t = 0) := by
  filter_upwards [ae_all_iff.mpr (tested_jump_l28 h), time_simple D, time_cases D,
    D.all_atoms_ge_one, D.all_atoms_positive] with ω hw hs hc ha hp
  have hl (t) := (pair_limit (X t ω)).sub (pair_limit (Function.leftLim (fun r => X r ω) t))
  constructor
  · intro p hN ht
    refine tendsto_nhds_unique_of_eventuallyEq (hl p.1) tendsto_const_nhds ?_
    filter_upwards [test_one p.2.1] with n hn
    rw [hw n p.1 ht, time_dirac (ha p hN) (hs _ ht), integral_dirac]
    simp only [markTest, testField, hn, mul_one, max_eq_left (hp p hN).le, mul_comm]
  · intro t ht hnone
    rcases hc t ht with hz | ⟨p,hpt,hN,_⟩
    · refine tendsto_nhds_unique_of_eventuallyEq (hl t) tendsto_const_nhds ?_
      filter_upwards with n
      rw [hw n t ht, hz, integral_zero_measure]
    · exact (hN (hnone p hpt)).elim

end Unified.Local16
end
end

/- Unified/Local16/Ordered.lean at 710c9d1, SHA256 a876f1b46e0437c37a88ac187b1e8f1cbac9c96e586fe943f0b110760a9e5611 -/
section
open MeasureTheory Set Filter Topology Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ}

theorem ordered_mass_jumps_l28 [F.IsComplete P] (hξ : 0 < ξ) (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u)
    (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) :
    ∀ᵐ ω ∂P, let M := massDifference X Y ω;
      (∀ p : Point, D.N ω {p} ≠ 0 →
        M p.1 - Function.leftLim M p.1 = p.2.2 * regularGap A ξ γ u v ω p.1 p.2.1) ∧
      (∀ t : ℝ≥0, 0 < t → (∀ p : Point, p.1 = t → D.N ω {p} = 0) →
        M t - Function.leftLim M t = 0) ∧
      (∀ t : ℝ≥0, 0 < t → Function.leftLim M t ≤ M t) := by
  have hγ0 := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans hγ.1
  have hzero := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  filter_upwards [hx.paths.cadlag,hy.paths.cadlag,mass_jumps_l28 hx,mass_jumps_l28 hy,
    atom_order_l28 D hx.paths hy.paths ho,D.all_atoms_positive,hzero] with ω hX hY hu hv hw hp hz
  intro M
  have hj (p : Point) (h : D.N ω {p} ≠ 0) :
      M p.1 - Function.leftLim M p.1 = p.2.2 * regularGap A ξ γ u v ω p.1 p.2.1 := by
    have ht : 0 < p.1 := by
      apply pos_of_ne_zero
      intro he
      have hs : {p} ⊆ {q : Point | q.1 = 0} := singleton_subset_iff.mpr he
      exact h (measure_mono_null hs hz)
    unfold M
    rw [massDifference_jump hX hY ht, hu.1 p h ht, hv.1 p h ht, regularGap, mul_sub]
  have hn (t : ℝ≥0) (ht : 0 < t) (he : ∀ p : Point, p.1 = t → D.N ω {p} = 0) :
      M t - Function.leftLim M t = 0 := by
    unfold M
    rw [massDifference_jump hX hY ht, hu.2 t ht he, hv.2 t ht he, sub_zero]
  refine ⟨hj,hn,fun t ht => sub_nonneg.mp ?_⟩
  by_cases he : ∀ p : Point, p.1 = t → D.N ω {p} = 0
  · exact (hn t ht he).ge
  push Not at he
  obtain ⟨p,rfl,hp'⟩ := he
  rw [hj p hp']
  exact mul_nonneg (hp p hp').le (regular_gap_bounds (A := A) (u := u) (v := v)
    (s := p.1) (ω := ω) (y := p.2.1) hξ hγ0 hγ.2.le (hw p hp')).1

end Unified.Local16
end
end

/- Unified/Local16/TrueMass.lean at 710c9d1, SHA256 574c08b440bf2fd61cf68e23dbdb5cabcf95f2c766feed3abdf76b83a934afd6 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ} [F.IsComplete P] [F.IsRightContinuous]

theorem mass_martingale_l28 (hA : Bornology.IsBounded A)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hu : RootBound a P A ξ γ u) :
    Martingale (fun t ω => ((X t ω).mass : ℝ)) F P := by
  have hi : Compensated D (driver (fun w s y => shifted A ξ γ y (u s w y))) (massNoise X μ) := by
    have hg : driver (fun w s y => shifted A ξ γ y (u s w y)) =
        markTest (shifted A ξ γ) u (fun _ => 1) := by
      funext z
      simp only [driver,markTest,testField,one_mul]
    rw [hg]
    exact constant_equation_l28 hA hx
  have he : (fun t ω => ((X t ω).mass : ℝ)) =
      massNoise X μ + (fun _ _ => (μ.mass : ℝ)) := by
    funext t ω
    simp only [massNoise,Pi.add_apply,sub_add_cancel]
  rw [he]
  exact (root_martingale hi hu).add (martingale_const F P _)

theorem mass_difference_martingale_l28 (hA : Bornology.IsBounded A)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (hu : RootBound a P A ξ γ u) (hv : RootBound a P A ξ γ v) :
    Martingale (fun t ω => massDifference X Y ω t) F P :=
  (mass_martingale_l28 hA hx hu).sub (mass_martingale_l28 hA hy hv)

end Unified.Local16
end
end
