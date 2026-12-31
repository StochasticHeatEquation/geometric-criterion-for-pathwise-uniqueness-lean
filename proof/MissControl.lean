import LocalTest

/- The miss direction uses one additional spectral exponent 254/1020.
No continuity in the spatial centre or simultaneous conditional versions
over uncountably many centres are required. -/
open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

noncomputable def interpolationFactor :=
  peak 128 / (peak 1 ^ (1/255:ℝ) * peak 256 ^ (254/255:ℝ))

theorem interpolationFactorPos : 0 < interpolationFactor := by
  unfold interpolationFactor peak
  positivity

theorem kernelInterpolate (x : ℝ) : heatKernel 128 x =
    interpolationFactor * (heatKernel 1 x ^ (1/255:ℝ) * heatKernel 256 x ^ (254/255:ℝ)) := by
  have p : 0 < peak 1 := by unfold peak; positivity
  have q : 0 < peak 256 := by unfold peak; positivity
  rw [heatKernel, ite_eq_left (show (0:ℝ) < 128 by norm_num),heatKernel, ite_eq_left zero_lt_one,
    heatKernel, ite_eq_left (show (0:ℝ) < 256 by norm_num)]
  change peak 128 * _ = interpolationFactor *
    ((peak 1 * _) ^ (1/255:ℝ) * (peak 256 * _) ^ (254/255:ℝ))
  rw [Real.mul_rpow p.le (Real.exp_pos _).le,Real.mul_rpow q.le (Real.exp_pos _).le,
    mul_mul_mul_comm _ (Real.exp _ ^ (1/255:ℝ)), ← Real.exp_mul,← Real.exp_mul,← Real.exp_add]
  rw [show -x^2/(2*1)*(1/255) + -x^2/(2*256)*(254/255) = -x^2/(2*128) by ring]
  unfold interpolationFactor
  field_simp

theorem momentInterpolate (ν : FiniteMeasure ℝ) :
    heatMoment ν 128 ≤ interpolationFactor *
      (heatMoment ν 1 ^ (1/255:ℝ) * heatMoment ν 256 ^ (254/255:ℝ)) := by
  let f := fun x : ℝ => heatKernel 1 x ^ (1/255:ℝ)
  let g := fun x : ℝ => heatKernel 256 x ^ (254/255:ℝ)
  let m := (ν : Measure ℝ)
  have p : Real.HolderConjugate 255 (255/254) := Real.holderConjugate_iff.mpr (by norm_num)
  have i : MemLp f (ENNReal.ofReal 255) m := powerMemLp ν zero_lt_one (by norm_num) _
  have j : MemLp g (ENNReal.ofReal (255/254)) m := powerMemLp ν (by norm_num) (by norm_num) _
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg p
    (show 0 ≤ᵐ[m] f from ae_of_all m fun _ => Real.rpow_nonneg (heatKernel_nonneg _ _) _)
    (show 0 ≤ᵐ[m] g from ae_of_all m fun _ => Real.rpow_nonneg (heatKernel_nonneg _ _) _) i j
  have e (x) : (f x)^((255:ℝ)) = heatKernel 1 x := by
    unfold f
    rw [← Real.rpow_mul (heatKernel_nonneg _ _)]
    norm_num
  have d (x) : (g x)^((255/254:ℝ)) = heatKernel 256 x := by
    unfold g
    rw [← Real.rpow_mul (heatKernel_nonneg _ _)]
    norm_num
  simp_rw [e,d,show 1/(255/254:ℝ) = 254/255 by norm_num] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h interpolationFactorPos.le)
  unfold heatMoment
  simp_rw [kernelInterpolate,integral_const_mul]
  exact le_rfl

noncomputable def missWeight (ν : FiniteMeasure ℝ) :=
  (heatMoment ν 256 ^ (254/1020:ℝ) + heatMoment ν 128 ^ (1/2:ℝ)) *
    (1+heatMoment ν 1)^(-8:ℝ)

noncomputable def hitBox (L : ℝ) (ν : FiniteMeasure ℝ) : Prop :=
  L⁻¹ ≤ heatMoment ν 1 ∧ heatMoment ν 128 ≤ L

theorem missWeightNonneg (ν : FiniteMeasure ℝ) : 0 ≤ missWeight ν := by
  have a := heatMomentNonneg ν 256
  have b := heatMomentNonneg ν 128
  have c := heatMomentNonneg ν 1
  unfold missWeight
  positivity

theorem missWeightMeas : Measurable missWeight :=
  (((heatMomentMeas (by norm_num : (0:ℝ) < 256)).pow_const _).add
    ((heatMomentMeas (by norm_num : (0:ℝ) < 128)).pow_const _)).mul
    ((measurable_const.add (heatMomentMeas zero_lt_one)).pow_const _)

theorem boxComplement {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ ν, ¬ hitBox L ν → wide 128 ν ≤ ε * missWeight ν := by
  let A := interpolationFactor ^ (1/4:ℝ)
  have pa := Real.rpow_pos_of_pos interpolationFactorPos (1/4:ℝ)
  let d := (ε/A)^(1020:ℝ)
  have pd : 0 < d := by unfold d A; positivity
  let L := max d⁻¹ (ε^(-4:ℝ))
  have pl : 0 < L := by unfold L; positivity
  refine ⟨L,pl,fun ν out => ?_⟩
  let Y := heatMoment ν 128
  let Z := heatMoment ν 1
  let W := heatMoment ν 256
  have py : 0 ≤ Y := heatMomentNonneg _ _
  have pz : 0 ≤ Z := heatMomentNonneg _ _
  have pw : 0 ≤ W := heatMomentNonneg _ _
  unfold missWeight
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (show Y^(1/4:ℝ) ≤ ε * (W^(254/1020:ℝ) + Y^(1/2:ℝ)) from ?_)
    (Real.rpow_nonneg (show 0 ≤ 1+Z by positivity) _)
  by_cases hy : Y ≤ L
  · have hz : Z ≤ d := (le_of_not_ge fun h => out ⟨h,hy⟩).trans
      ((inv_anti₀ (by positivity : 0 < d⁻¹) (le_max_left _ _)).trans_eq (inv_inv d))
    have i := Real.rpow_le_rpow py (momentInterpolate ν) (by norm_num : (0:ℝ) ≤ 1/4)
    change Y ^ (1/4:ℝ) ≤ (interpolationFactor * (Z^(1/255:ℝ)*W^(254/255:ℝ)))^(1/4:ℝ) at i
    rw [Real.mul_rpow interpolationFactorPos.le (by positivity),
      Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul pz,← Real.rpow_mul pw,
      show (1/255:ℝ)*(1/4)=1/1020 by norm_num,
      show (254/255:ℝ)*(1/4)=254/1020 by norm_num,← mul_assoc] at i
    have z := Real.rpow_le_rpow pz hz (by norm_num : (0:ℝ) ≤ 1/1020)
    unfold d at z
    have a : 0 < A := pa
    rw [← Real.rpow_mul (by positivity : 0 ≤ ε/A),show (1020:ℝ)*(1/1020)=1 by norm_num,
      Real.rpow_one] at z
    exact i.trans (mul_le_mul ((le_div_iff₀' a).mp z) (le_add_of_nonneg_right (by positivity))
      (by positivity) he.le)
  have y := (le_max_right _ _).trans (le_of_not_ge hy)
  have i := Real.rpow_le_rpow (by positivity) y (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← Real.rpow_mul he.le,show (-4:ℝ)*(1/4) = -1 by norm_num,Real.rpow_neg_one] at i
  have b := (inv_le_iff_one_le_mul₀ he).mp i
  have j := mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ Y^(1/4:ℝ))
  rw [one_mul,mul_comm (Y^(1/4:ℝ)) ε,mul_assoc,← Real.rpow_add_of_nonneg py (by norm_num) (by norm_num),
    show (1/4:ℝ)+1/4=1/2 by norm_num] at j
  exact j.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) he.le)


variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {α γ k ρ T l r a b : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {Φ : FiniteMeasure ℝ → ℝ} {E : Set Ω}

/-- Single-centre bound at time T for a general spectral weight. -/
noncomputable def spectralMoment (P : Measure Ω) (X : Paths.Process Ω) (k ρ T : ℝ)
    (W : FiniteMeasure ℝ → ℝ) : Prop :=
  ∀ l r : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ T → ∀ x ∈ Icc l r,
    Integrable (atZoom W X k h T x) P ∧ (∫ w, atZoom W X k h T x w ∂P) ≤ C * h^ρ

noncomputable def powerWeight (D p : ℝ) (ν : FiniteMeasure ℝ) :=
  heatMoment ν D ^ p * (1+heatMoment ν 1)^(-8:ℝ)

/-- The four exponents actually used for moments and the miss estimate
are all within the wider spectral range. -/
noncomputable def fourMoments (P : Measure Ω) (X : Paths.Process Ω) (k ρ T : ℝ) : Prop :=
  spectralMoment P X k ρ T (powerWeight 128 (1/2)) ∧
  spectralMoment P X k ρ T (powerWeight 256 (1/4)) ∧
  spectralMoment P X k ρ T (powerWeight 256 (3/4)) ∧
  spectralMoment P X k ρ T (powerWeight 256 (254/1020))

theorem spectralMomentAdd {U V : FiniteMeasure ℝ → ℝ}
    (u : spectralMoment P X k ρ T U) (v : spectralMoment P X k ρ T V) :
    spectralMoment P X k ρ T (U+V) := by
  intro a b
  obtain ⟨C,hc,c⟩ := u a b
  obtain ⟨D,hd,d⟩ := v a b
  refine ⟨C+D,add_nonneg hc hd,fun h hh ht x hx => ?_⟩
  obtain ⟨i,p⟩ := c h hh ht x hx
  obtain ⟨j,q⟩ := d h hh ht x hx
  rw [add_mul]
  refine ⟨i.add j,?_⟩
  exact (integral_add' i j).trans_le (add_le_add p q)

theorem fourToProfiles (p : fourMoments P X k ρ T) :
    profileInput P X k ρ T ∧ spectralMoment P X k ρ T missWeight := by
  obtain ⟨a,b,c,d⟩ := p
  have i : spectralMoment P X k ρ T momentWeight :=
    spectralMomentAdd a (spectralMomentAdd b c)
  constructor
  · intro l r
    obtain ⟨C,hc,y⟩ := i l r
    exact ⟨C,hc,fun h hh ht => y h hh (by linarith)⟩
  · rw [show missWeight = powerWeight 256 (254/1020) + powerWeight 128 (1/2) by
      ext ν; simp only [missWeight,powerWeight,Pi.add_apply,add_mul]]
    exact spectralMomentAdd d a

noncomputable def weightCost (X : Paths.Process Ω) (k ρ T l r : ℝ) (n : ℕ) (w : Ω) :=
  ∫⁻ x in Icc l r, boundarySequence missWeight X k ρ T n w x

variable [IsProbabilityMeasure P]

theorem costMean (path : Paths.PathData P F α μ X u) (ht : 0 < T)
    (bound : spectralMoment P X k ρ T missWeight) (l r : ℝ) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ n, Measurable (weightCost X k ρ T l r n) ∧
      (∫⁻ w, weightCost X k ρ T l r n w ∂P) ≤ M := by
  obtain ⟨C,_,b⟩ := bound l r
  refine ⟨ENNReal.ofReal C * volume (Icc l r),
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top isCompact_Icc.measure_lt_top).ne,fun n => ?_⟩
  let h := halfScale T n
  have hh : 0 < h := (halfScaleRange ht n).1
  have mD := densityMeas path missWeightMeas k ρ T h
  refine ⟨mD.lintegral_prod_right',?_⟩
  unfold weightCost boundarySequence
  rw [lintegral_lintegral_swap mD.aemeasurable,← setLIntegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  obtain ⟨i,p⟩ := b h hh (by unfold h; linarith [(halfScaleRange ht n).2]) x hx
  have j := i.const_mul (h^(-ρ))
  have eq := ofReal_integral_eq_lintegral_ofReal j
    (ae_of_all _ fun _ => mul_nonneg (Real.rpow_nonneg hh.le _) (missWeightNonneg _))
  refine eq.symm.trans_le (ENNReal.ofReal_le_ofReal ?_)
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left p (Real.rpow_nonneg hh.le (-ρ))).trans_eq ?_
  rw [Real.rpow_neg hh.le]
  have z := Real.rpow_pos_of_pos hh ρ
  field_simp

noncomputable def boxHitInput (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (X : Paths.Process Ω) (k : ℝ) {T : ℝ} (ht : 0 < T) (E : Set Ω) (l r : ℝ) : Prop :=
  AEStronglyMeasurable[⨆ n, dyadicInfo F ht n] (E.indicator (fun _ => (1:ℝ))) P ∧
    ∀ L : ℝ, 0 < L → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ x ∈ Icc l r, ∀ᵐ w ∂P,
      hitBox L (zoomState (X (T-halfScale T n).toNNReal w) (halfScale T n) k x) →
        δ ≤ P[E.indicator (fun _ => (1:ℝ)) | dyadicInfo F ht n] w

theorem pastMiss {G : Filtration ℕ m}
    (pre : AEStronglyMeasurable[⨆ n, G n] (E.indicator (fun _ => (1:ℝ))) P) :
    ∀ᵐ w ∂P.restrict Eᶜ,
      Tendsto (fun n => P[E.indicator (fun _ => (1:ℝ)) | G n] w) atTop (𝓝 0) := by
  let q := E.indicator (fun _ => (1:ℝ))
  have le : (⨆ n, G n) ≤ m := iSup_le G.le
  have i : Integrable q P := (integrable_const (1:ℝ)).mono' (pre.mono le)
    (ae_of_all _ fun w => by by_cases h : w ∈ E <;> simp [q,h])
  have e := condExp_of_aestronglyMeasurable' le pre i
  have a : ∀ᵐ w ∂P.restrict Eᶜ, w ∉ E := by
    apply ae_restrict_mem₀
    rw [show Eᶜ = q ⁻¹' {0} by ext w; by_cases h : w ∈ E <;> simp [q,h]]
    exact i.aemeasurable.nullMeasurable (measurableSet_singleton _)
  filter_upwards [ae_restrict_of_ae (tendsto_ae_condExp (μ := P) (ℱ := G) q),
    ae_restrict_of_ae e,a] with w hw eq h
  rw [indicator_of_notMem h] at eq
  rw [← eq]
  exact hw


/-- Turn a conditional hit bound at each centre separately into a spatial
bound on almost every sample. This avoids an uncountable intersection. -/
theorem exclusionByFubini {D W : Ω → ℝ → ℝ≥0∞} {q : Ω → ℝ} {δ : ℝ} {e : ℝ≥0∞}
    (mD : Measurable fun p : Ω × ℝ => D p.1 p.2)
    (mW : Measurable fun p : Ω × ℝ => W p.1 p.2)
    (mq : Measurable q)
    (each : ∀ x ∈ Icc l r, ∀ᵐ w ∂P, q w < δ → D w x ≤ e * W w x) :
    ∀ᵐ w ∂P, q w < δ →
      (∫⁻ x in Icc l r, D w x) ≤ e * ∫⁻ x in Icc l r, W w x := by
  have ms : MeasurableSet {p : Ω × ℝ | q p.1 < δ → D p.1 p.2 ≤ e * W p.1 p.2} :=
    (measurableSet_lt (mq.comp measurable_fst) measurable_const).imp
      (measurableSet_le mD (measurable_const.mul mW))
  have joint : ∀ᵐ w ∂P, ∀ᵐ x ∂volume.restrict (Icc l r), q w < δ → D w x ≤ e * W w x :=
    (Measure.ae_ae_comm ms).mpr ((ae_restrict_mem measurableSet_Icc).mono each)
  filter_upwards [joint] with w hw h
  have m : Measurable (W w) := mW.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_const_mul _ m]
  exact lintegral_mono_ae (hw.mono fun x hx => hx h)

theorem tailFromBoxes (path : Paths.PathData P F α μ X u)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (ht : 0 < T) (hl : l < a) (hr : b < r) (pr : spectralMoment P X k ρ T missWeight)
    (hit : boxHitInput P F X k ht E l r) :
    tailInput P (boundarySequence Φ X k ρ T) Eᶜ a b := by
  obtain ⟨M,fin,cost⟩ := costMean path ht pr l r
  let e (i : ℕ) := 1 / ((i:ℝ)+1)
  have et : Tendsto (fun i => ENNReal.ofReal (e i)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨l,r,weightCost X k ρ T l r,fun i => ENNReal.ofReal (e i),M,hl,hr,fin,et,cost,
    fun i => ?_⟩
  have he : 0 < e i := by unfold e; positivity
  obtain ⟨L,pl,off⟩ := boxComplement he
  obtain ⟨δ,pδ,lower⟩ := hit.2 L pl
  let G := dyadicInfo F ht
  let q (n : ℕ) := P[E.indicator (fun _ => (1:ℝ)) | G n]
  have xfer (n : ℕ) :
      ∀ᵐ w ∂P, (∀ x ∈ Icc l r, ∀ᵐ z ∂P,
        hitBox L (zoomState (X (T-halfScale T n).toNNReal z) (halfScale T n) k x) → δ ≤ q n z) →
      q n w < δ → (∫⁻ x in Icc l r, boundarySequence Φ X k ρ T n w x) ≤
        ENNReal.ofReal (e i) * weightCost X k ρ T l r n w := by
    rw [eventually_imp_distrib_left]
    intro low
    refine exclusionByFubini (D := boundarySequence Φ X k ρ T n)
      (W := boundarySequence missWeight X k ρ T n)
      (densityMeas path mΦ _ _ _ _) (densityMeas path missWeightMeas _ _ _ _)
      (stronglyMeasurable_condExp.measurable.mono (G.le n) le_rfl) ?_
    intro x hx
    filter_upwards [low x hx] with w hw hq
    let h := halfScale T n
    let ν := zoomState (X (T-h).toNNReal w) h k x
    have bd := (dom ν).2.trans (off ν (fun b => (not_le.mpr hq) (hw b)))
    unfold boundarySequence boundaryDensity
    rw [← ENNReal.ofReal_mul he.le,mul_left_comm (e i)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left bd
      (Real.rpow_nonneg (halfScaleRange ht n).1.le _))
  filter_upwards [pastMiss (G := G) hit.1,ae_restrict_of_ae (ae_all_iff.mpr xfer)] with w hw hx
  filter_upwards [lower,hw.eventually (gt_mem_nhds pδ)] with n b h
  exact hx n b h

end CriticalGeometry
