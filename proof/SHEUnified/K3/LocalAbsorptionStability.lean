import Unified.Theory12.HeatAbsorbedProfileMain
import Unified.Local19.AbsorptionSignEstimate

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped ENNReal
open Unified.Theory12 Unified.Local19 Unified.Local19.AbsorptionSign

namespace SHEUnified.K3

variable {γ δ t ε M : ℝ} {f : AbsorptionSign.Test} {I J : Set ℝ}
  {A : Set (ℝ → ℝ)} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {g : Ω → ℝ → ℝ} {η : Ω → Source}

/-- The scalar profiles agree by definition. In the integral only the diagonal
    has a different zero-time heat convention. -/
theorem mild_bar (hd : 0 < δ) (ht : t ∈ T) (γ : ℝ) (f : AbsorptionSign.Test)
    (a : ℝ → ℝ) (x : ℝ) :
    mild δ γ f a (profile γ f a) (t,x) = HAP.bar γ f a δ t x := by
  unfold mild HAP.bar
  congr 1
  · exact (ite_eq_right (mul_pos hd ht.1).ne' : HAP.heat (δ*t) a x = K (δ*t) a x).symm
  unfold convolution recent
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (show ∀ᵐ v ∂volume, v ≠ t from ae_iff.mpr (by simp))] with v hv
  exact (ite_eq_right (mul_ne_zero hd.ne' (sub_ne_zero.mpr (Ne.symm hv))) :
    HAP.heat (δ*(t-v)) (HAP.src γ f a v) x = K (δ*(t-v)) (HAP.src γ f a v) x).symm

theorem profile_error_int [IsFiniteMeasure (volume.restrict J)]
    (hd : 0 < δ) (ht : t ∈ T) (hγ : γ ∈ Ioo (0:ℝ) 1) (hf : ∀ x, 0 ≤ f x)
    (hJ : MeasurableSet J) (supp : ∀ x ∉ J, f x = 0)
    {a : ℝ → ℝ} (ia : Integrable a) (na : 0 ≤ᵐ[volume] a) :
    Integrable (fun x => HAP.bar γ f a δ t x - HAP.z γ f a t x) := by
  have iz : Integrable (HAP.z γ f a t) := by
    have m := ia.aestronglyMeasurable.aemeasurable
    have n := f.continuous.measurable
    refine ia.mono_nonneg ?_ ?_ ?_
    · exact ((((m.pow_const (1-γ)).sub (measurable_const.mul
        (measurable_const.mul n)).aemeasurable).max aemeasurable_const).pow_const
          (1-γ)⁻¹).aestronglyMeasurable
    · exact na.mono fun x hx => (profile_bound hγ hf (g:=a) ht hx).1
    · exact na.mono fun x hx => (profile_bound hγ hf (g:=a) ht hx).2
  obtain ⟨b,mb,ib,z,e⟩ := AbsorptionSign.extend (profile_int hγ hf hJ supp ia na)
  have ik : Integrable (K (δ*t) a) := by
    have h : HAP.heat (δ*t) a = K (δ*t) a := funext fun _ => ite_eq_right (mul_pos hd ht.1).ne'
    rw [← h]
    exact HAP.heat_int ia (mul_pos hd ht.1).le
  refine ((ik.sub (flow_bound hd mb ib t).1).sub iz).congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [Pi.sub_apply, Pi.sub_apply, eq_flow hd z e ht, ← mild_bar hd ht]
  rfl

theorem remainder_meas (δ γ : ℝ) (f : AbsorptionSign.Test)
    (mg : Measurable (Function.uncurry g)) (me : Measurable (Function.uncurry η)) :
    Measurable (fun p : Ω × Plane => remainder δ γ f (g p.1) (η p.1) p.2) := by
  have mz : Measurable (fun p : Ω × Plane => profile γ f (g p.1) p.2) := by
    have a : Measurable (fun p : Ω × Plane => g p.1 p.2.2) :=
      mg.comp (measurable_fst.prodMk measurable_snd.snd)
    have b : Measurable (fun p : Ω × Plane => f p.2.2) := f.continuous.measurable.comp measurable_snd.snd
    exact (((a.pow_const (1-γ)).sub (measurable_const.mul
      (measurable_snd.fst.mul b))).max measurable_const).pow_const (1-γ)⁻¹
  have mk : Measurable (fun p : Ω × Plane => K (δ*p.2.1) (g p.1) p.2.2) := by
    have k : Measurable (fun p : (Ω × Plane) × ℝ =>
        heatKernel (δ*p.1.2.1) (p.1.2.2-p.2) * g p.1.1 p.2) :=
      (mkern (by fun_prop) (by fun_prop)).mul
        (mg.comp (measurable_fst.fst.prodMk measurable_snd))
    exact k.stronglyMeasurable.integral_prod_right'.measurable
  have mc : Measurable (fun p : Ω × Plane =>
      convolution δ (sink γ f (profile γ f (g p.1))) p.2.1 p.2.2) := by
    have k : Measurable (fun p : ((Ω × Plane) × ℝ) × ℝ =>
        heatKernel (δ*(p.1.1.2.1-p.1.2)) (p.1.1.2.2-p.2) *
          (f p.2 * profile γ f (g p.1.1.1) (p.1.2,p.2) ^ γ)) :=
      (mkern (by fun_prop) (by fun_prop)).mul ((f.continuous.measurable.comp measurable_snd).mul
        ((mz.comp (show Measurable (fun p : ((Ω × Plane) × ℝ) × ℝ =>
          (p.1.1.1,p.1.2,p.2)) by fun_prop)).pow_const γ))
    have m : MeasurableSet {p : (Ω × Plane) × ℝ | p.2 ∈ Ioc 0 p.1.2.1} :=
      (measurableSet_lt (measurable_const (a:=(0:ℝ))) (show Measurable (fun p : (Ω × Plane) × ℝ => p.2) from measurable_snd)).inter
        (measurableSet_le measurable_snd measurable_fst.snd.fst)
    have b := k.stronglyMeasurable.integral_prod_right' (ν:=volume)
    have h := (b.indicator m).integral_prod_right' (ν:=volume) |>.measurable
    unfold convolution recent
    simp_rw [← integral_indicator measurableSet_Ioc]
    exact h
  exact (me.add (mk.sub mc)).sub mz

/-- Expected local L¹ size, before any finiteness assumption. -/
def sizeAt (P : Measure Ω) (I : Set ℝ) (a : Ω → Source) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ x in I, ‖a ω (t,x)‖ₑ ∂volume ∂P

theorem slice_control [IsFiniteMeasure (volume.restrict J)]
    (hd : 0 < δ) (ht : t ∈ T) (hγ : γ ∈ Ioo (0:ℝ) 1) (hf : ∀ x, 0 ≤ f x)
    (hJ : MeasurableSet J) (supp : ∀ x ∉ J, f x = 0)
    (ha : ∀ a ∈ A, Integrable a ∧ 0 ≤ᵐ[volume] a ∧ HAP.mass128 a ≤ M)
    (ag : ∀ᵐ ω ∂P, g ω ∈ A)
    (b : ∀ a ∈ A, (∫ x in I, |HAP.bar γ f a δ t x - HAP.z γ f a t x|) ≤ ε)
    (noise : sizeAt P I η t ≤ ENNReal.ofReal ε) :
    sizeAt P I (fun ω => remainder δ γ f (g ω) (η ω)) t ≤
      ENNReal.ofReal ε + ENNReal.ofReal ε := by
  let n := fun ω => ∫⁻ x in I, ‖η ω (t,x)‖ₑ
  have hr : sizeAt P I (fun ω => remainder δ γ f (g ω) (η ω)) t ≤
      ∫⁻ ω, n ω + ENNReal.ofReal ε ∂P := by
    unfold sizeAt
    apply lintegral_mono_ae
    filter_upwards [ag] with ω hω
    let d := fun x => HAP.bar γ f (g ω) δ t x - HAP.z γ f (g ω) t x
    have i : Integrable d (volume.restrict I) :=
      (profile_error_int hd ht hγ hf hJ supp (ha _ hω).1 (ha _ hω).2.1).restrict
    have h : (∫⁻ x in I, ‖d x‖ₑ) ≤ ENNReal.ofReal ε := by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm i]
      exact ENNReal.ofReal_le_ofReal (b _ hω)
    refine le_trans ?_ (add_le_add (le_refl (n ω)) h)
    unfold n
    rw [← lintegral_add_right' _ i.aestronglyMeasurable.aemeasurable.eNorm]
    apply lintegral_mono
    intro x
    simp only [remainder, Pi.sub_apply, Pi.add_apply, mild_bar hd ht, add_sub_assoc]
    exact eNorm_add_le (η ω (t,x)) (d x)
  rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one] at hr
  exact hr.trans (add_le_add noise le_rfl)

theorem extract_L1 {S : Type*} [MeasurableSpace S] {ν : Measure S} [SFinite ν]
    {a : Ω → S → ℝ} (ma : Measurable (Function.uncurry a)) (he : 0 ≤ ε)
    (bound : (∫⁻ ω, ∫⁻ x, ‖a ω x‖ₑ ∂ν ∂P) ≤ ENNReal.ofReal ε) :
    (∀ᵐ ω ∂P, Integrable (a ω) ν) ∧
    Integrable (fun ω => ∫ x, |a ω x| ∂ν) P ∧
    (∫ ω, ∫ x, |a ω x| ∂ν ∂P) ≤ ε := by
  have h : (∫⁻ p, ‖Function.uncurry a p‖ₑ ∂P.prod ν) ≤ ENNReal.ofReal ε := by
    rw [lintegral_prod _ ma.eNorm.aemeasurable]
    exact bound
  have i : Integrable (Function.uncurry a) (P.prod ν) :=
    ⟨ma.aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
  obtain ⟨u,v⟩ := (integrable_prod_iff i.aestronglyMeasurable).mp i
  refine ⟨u,v,?_⟩
  rw [← ofReal_integral_norm_eq_lintegral_eNorm i, integral_prod _ i.norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff he).mp h

theorem rect_control {a : Ω → Source} (ma : Measurable (Function.uncurry a))
    (h : ∀ t ∈ T, sizeAt P J a t ≤ ENNReal.ofReal ε) :
    (∫⁻ ω, ∫⁻ p, ‖a ω p‖ₑ ∂rect J ∂P) ≤ ENNReal.ofReal ε := by
  have mm : Measurable (fun p : (Ω × ℝ) × ℝ => ‖a p.1.1 (p.1.2,p.2)‖ₑ) :=
    (ma.comp (show Measurable (fun p : (Ω × ℝ) × ℝ => (p.1.1,p.1.2,p.2)) by fun_prop)).eNorm
  have m : Measurable (fun p : Ω × ℝ => ∫⁻ x in J, ‖a p.1 (p.2,x)‖ₑ) :=
    mm.lintegral_prod_right'
  have b (ω : Ω) : (∫⁻ p, ‖a ω p‖ₑ ∂rect J) =
      ∫⁻ t in T, ∫⁻ x in J, ‖a ω (t,x)‖ₑ := by
    have mw : Measurable (a ω) := ma.comp (measurable_const.prodMk measurable_id)
    exact lintegral_prod _ mw.eNorm.aemeasurable
  simp_rw [b]
  rw [lintegral_lintegral_swap (f:=fun ω t => ∫⁻ x in J, ‖a ω (t,x)‖ₑ) m.aemeasurable]
  refine le_trans (b:=∫⁻ _ in T, ENNReal.ofReal ε) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet T from measurableSet_Ioc)] with t ht
    exact h t ht
  simp [T]

structure Bounds (P : Measure Ω) (I J : Set ℝ) (a : Ω → Source) (ε : ℝ) : Prop where
  i1 : ∀ᵐ ω ∂P, IntegrableOn (row (a ω) 1) I
  ij : ∀ᵐ ω ∂P, Integrable (a ω) (rect J)
  e1 : Integrable (fun ω => atOne I (a ω)) P
  ej : Integrable (fun ω => avg J (a ω)) P
  small1 : (∫ ω, atOne I (a ω) ∂P) ≤ ε
  smallJ : (∫ ω, avg J (a ω) ∂P) ≤ ε

theorem bounds_of_slices {a : Ω → Source} (ma : Measurable (Function.uncurry a))
    (he : 0 ≤ ε) (one : sizeAt P I a 1 ≤ ENNReal.ofReal ε)
    (times : ∀ t ∈ T, sizeAt P J a t ≤ ENNReal.ofReal ε) : Bounds P I J a ε := by
  have m1 : Measurable (Function.uncurry (fun ω => row (a ω) 1)) :=
    ma.comp (show Measurable (fun p : Ω × ℝ => (p.1,(1:ℝ),p.2)) by fun_prop)
  obtain ⟨i1,e1,b1⟩ := extract_L1 (ν:=volume.restrict I) (P:=P) m1 he one
  obtain ⟨ij,ej,bj⟩ := extract_L1 ma he (rect_control ma times)
  exact ⟨i1,ij,e1,ej,b1,bj⟩

variable {ι : Type*} {α : ι → Type*} {l : Filter ι} {scale : ι → ℝ}
  {G : (i : ι) → α i → Ω → ℝ → ℝ} {U E : (i : ι) → α i → Ω → Source}

def NoiseSmall (P : Measure Ω) (l : Filter ι) (E : (i : ι) → α i → Ω → Source) :=
  ∀ a b : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ j, ∀ t ∈ T,
    sizeAt P (Icc a b) (E i j) t ≤ ENNReal.ofReal ε

theorem small_rows [IsFiniteMeasure (volume.restrict J)]
    (hd : ∀ i, 0 < scale i) (lim : Tendsto scale l (𝓝 0))
    (hγ : γ ∈ Ioo (0:ℝ) 1) (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    (hJ : MeasurableSet J) (supp : ∀ x ∉ J, f x = 0)
    (ha : ∀ a ∈ A, Integrable a ∧ 0 ≤ᵐ[volume] a ∧ HAP.mass128 a ≤ M)
    (hc : HAP.localCompact A) (ag : ∀ i j, ∀ᵐ ω ∂P, G i j ω ∈ A)
    (noise : NoiseSmall P l E) (a b : ℝ) (he : 0 < ε) :
    ∀ᶠ i in l, ∀ j, ∀ t ∈ T, sizeAt P (Icc a b)
      (fun ω => remainder (scale i) γ f (G i j ω) (E i j ω)) t ≤ ENNReal.ofReal ε := by
  obtain ⟨d,hp,h⟩ := (d_heat_absorbed_profile hγ.1 hγ.2 f.continuous sf hf ha hc).2.2.2
    (Icc a b) isCompact_Icc (ε/2) (half_pos he)
  filter_upwards [lim.eventually (gt_mem_nhds hp),noise a b (ε/2) (half_pos he)] with i hi n
  intro j t ht
  have q := slice_control (hd i) ht hγ hf hJ supp ha (ag i j)
    (fun u hu => h _ ⟨(hd i).le,hi.le⟩ u hu t ⟨ht.1.le,ht.2⟩) (n j t ht)
  rwa [← ENNReal.ofReal_add (half_pos he).le (half_pos he).le, add_halves] at q

/-- No integrability at large scales is needed. Only the eventual good
    indices are passed to the all-scales family estimate. -/
theorem local_absorption_stability
    (hd : ∀ i, 0 < scale i) (lim : Tendsto scale l (𝓝 0))
    (hγ : γ ∈ Ioo (0:ℝ) 1) (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    (ha : ∀ a ∈ A, Integrable a ∧ 0 ≤ᵐ[volume] a ∧ HAP.mass128 a ≤ M)
    (hc : HAP.localCompact A) (ag : ∀ i j, ∀ᵐ ω ∂P, G i j ω ∈ A)
    (mg : ∀ i j, Measurable (Function.uncurry (G i j)))
    (mu : ∀ i j, Measurable (fun p : Ω × ℝ => U i j p.1 (1,p.2)))
    (me : ∀ i j, Measurable (Function.uncurry (E i j)))
    (eqn : ∀ i j, ∀ᵐ ω ∂P, Duhamel (scale i) γ f (G i j ω) (U i j ω) (E i j ω))
    (noise : NoiseSmall P l E) (a b : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ j,
      (∀ᵐ ω ∂P, IntegrableOn (row (U i j ω - profile γ f (G i j ω)) 1) (Icc a b)) ∧
      Integrable (fun ω => atOne (Icc a b) (U i j ω - profile γ f (G i j ω))) P ∧
      |∫ ω, atOne (Icc a b) (U i j ω - profile γ f (G i j ω)) ∂P| < ε := by
  obtain ⟨c,hc'⟩ := sf.bddBelow
  obtain ⟨d,hd'⟩ := sf.bddAbove
  have supp : ∀ x ∉ Icc c d, f x = 0 := by
    intro x hx
    by_contra h
    have m : x ∈ tsupport (⇑f) := subset_tsupport _ h
    exact hx ⟨hc' m,hd' m⟩
  let R := fun i (j : α i) ω => remainder (scale i) γ f (G i j ω) (E i j ω)
  have small (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ i in l, ∀ j, Bounds P (Icc a b) (Icc c d) (R i j) ε := by
    have r := small_rows (ε:=ε) hd lim hγ hf sf measurableSet_Icc supp ha hc ag noise
    filter_upwards [r a b he,r c d he] with i h k
    intro j
    exact bounds_of_slices (remainder_meas _ _ _ (mg i j) (me i j)) he.le
      (h j 1 ⟨zero_lt_one,le_rfl⟩) (k j)
  let good := fun i => {j : α i // Bounds P (Icc a b) (Icc c d) (R i j) 1}
  have family := d_absorption_family (α:=good) (l:=l) (P:=P) (I:=Icc a b)
    (g:=fun i j => G i j.val) (U:=fun i j => U i j.val) (η:=fun i j => E i j.val)
    hd hγ hf measurableSet_Icc supp (fun i j => eqn i j.val)
    (fun _ j => j.property.i1) (fun _ j => j.property.ij)
    (fun _ j => j.property.e1) (fun _ j => j.property.ej)
    (fun ε he => (small ε he).mono fun _ h j => (h j.val).small1)
    (fun ε he => (small ε he).mono fun _ h j => (h j.val).smallJ)
  intro ε he
  filter_upwards [small 1 zero_lt_one,family ε he] with i s h
  intro j
  have v := d_absorption_terminal_integrable (hd i) hγ hf measurableSet_Icc supp
    (eqn i j) (s j).i1 (s j).ij (s j).e1 (s j).ej (mg i j) (mu i j)
  exact ⟨v.1,v.2,h ⟨j,s j⟩⟩

/-- The two tolerances precede the choice of probability space and law.
    Noise on the target interval is only needed at time one. -/
theorem uniform_threshold
    (hγ : γ ∈ Ioo (0:ℝ) 1) (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    (ha : ∀ a ∈ A, Integrable a ∧ 0 ≤ᵐ[volume] a ∧ HAP.mass128 a ≤ M)
    (hc : HAP.localCompact A) (a b : ℝ) (he : 0 < ε) :
    ∃ c d : ℝ, ∃ s > (0:ℝ), ∃ ρ > (0:ℝ),
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (δ : ℝ) (_ : δ ∈ Ioc 0 s) (g : Ω → ℝ → ℝ) (U η : Ω → Source),
    (∀ᵐ ω ∂P, g ω ∈ A) → Measurable (Function.uncurry g) →
    Measurable (fun p : Ω × ℝ => U p.1 (1,p.2)) → Measurable (Function.uncurry η) →
    (∀ᵐ ω ∂P,
      (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), ∀ᵐ x ∂volume, 0 ≤ U ω (t,x)) ∧
      Integrable (sink γ f (U ω)) slab ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), ∀ᵐ x ∂volume,
        U ω (t,x) = mild δ γ f (g ω) (U ω) (t,x) + η ω (t,x)) ∧
      (∀ᵐ x ∂volume, U ω (1,x) = mild δ γ f (g ω) (U ω) (1,x) + η ω (1,x))) →
    sizeAt P (Icc a b) η 1 ≤ ENNReal.ofReal ρ →
    (∀ t ∈ T, sizeAt P (Icc c d) η t ≤ ENNReal.ofReal ρ) →
    (∀ᵐ ω ∂P, IntegrableOn (fun x => U ω (1,x) -
      Unified.Theory06.Vague.transform γ f (g ω) x) (Icc a b)) ∧
    Integrable (fun ω => ∫ x in Icc a b,
      |U ω (1,x) - Unified.Theory06.Vague.transform γ f (g ω) x|) P ∧
    (∫ ω, (∫ x in Icc a b,
      |U ω (1,x) - Unified.Theory06.Vague.transform γ f (g ω) x|) ∂P) < ε := by
  obtain ⟨c,hc'⟩ := sf.bddBelow
  obtain ⟨d,hd'⟩ := sf.bddAbove
  have supp : ∀ x ∉ Icc c d, f x = 0 := by
    intro x hx
    by_contra h
    have m : x ∈ tsupport (⇑f) := subset_tsupport _ h
    exact hx ⟨hc' m,hd' m⟩
  let C := ‖f‖ * volume.real (Icc c d) ^ (1-γ)
  have cp : 0 ≤ C := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg measureReal_nonneg _)
  have cont : Continuous (fun x : ℝ => x + C * x ^ γ) :=
    continuous_id.add (continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hγ.1.le)))
  have z : (0:ℝ) + C * (0:ℝ) ^ γ < ε := by simpa [Real.zero_rpow hγ.1.ne'] using he
  obtain ⟨x,xp,hx⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
    ((cont.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually (gt_mem_nhds z))).exists
  have h := (d_heat_absorbed_profile hγ.1 hγ.2 f.continuous sf hf ha hc).2.2.2
  obtain ⟨s,sp,hs⟩ := h (Icc a b) isCompact_Icc (x/2) (half_pos xp)
  obtain ⟨u,up,hu⟩ := h (Icc c d) isCompact_Icc (x/2) (half_pos xp)
  refine ⟨c,d,min s u,lt_min sp up,x/2,half_pos xp,?_⟩
  intro Ω _ P _ δ hδ g U η ag mg mu me raw one times
  have eqn : ∀ᵐ ω ∂P, Duhamel δ γ f (g ω) (U ω) (η ω) := by
    filter_upwards [ag,raw] with ω hω hU
    have t : volume.restrict (Ioo (0:ℝ) 1) = volume.restrict T :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc
    rw [t] at hU
    exact ⟨(ha _ hω).1,(ha _ hω).2.1,hU.1,hU.2.1,hU.2.2.1,hU.2.2.2⟩
  have one' := slice_control hδ.1 (show (1:ℝ) ∈ T from ⟨zero_lt_one,le_rfl⟩)
    hγ hf measurableSet_Icc supp ha ag
    (fun v hv => hs δ ⟨hδ.1.le, hδ.2.trans (min_le_left _ _)⟩ v hv 1 ⟨zero_le_one,le_rfl⟩) one
  have times' := fun t (ht : t ∈ T) => slice_control hδ.1 ht hγ hf measurableSet_Icc supp ha ag
    (fun v hv => hu δ ⟨hδ.1.le, hδ.2.trans (min_le_right _ _)⟩ v hv t ⟨ht.1.le,ht.2⟩) (times t ht)
  rw [← ENNReal.ofReal_add (half_pos xp).le (half_pos xp).le,add_halves] at one' times'
  have r := bounds_of_slices (remainder_meas δ γ f mg me) xp.le one' times'
  have i := d_absorption_terminal_integrable hδ.1 hγ hf measurableSet_Icc supp eqn
    r.i1 r.ij r.e1 r.ej mg mu
  have j := d_absorption_sign_estimate hδ.1 hγ hf measurableSet_Icc supp eqn
    r.i1 r.ij r.e1 r.ej
  have k := j.trans_lt ((add_le_add r.small1 (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _)
      r.smallJ hγ.1.le) cp)).trans_lt hx)
  refine ⟨?_,?_⟩
  · filter_upwards [i.1] with ω w
    change IntegrableOn (fun y => U ω (1,y) - profile γ f (g ω) (1,y)) (Icc a b) at w
    simpa only [profile,one_mul] using w
  simpa only [atOne,Pi.sub_apply,profile,one_mul] using And.intro i.2 k

end SHEUnified.K3
