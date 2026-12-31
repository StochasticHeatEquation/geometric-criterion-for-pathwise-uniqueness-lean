import Unified.ResolveIdentifyCube
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Uniqueness from truncated time Laplace comparisons at positive integer
rates. The transformation s ↦ exp(-s) turns these rates into the moments
of a finite measure on the unit interval. Right continuity removes the
exceptional times. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Resolve
namespace Time

private abbrev ν := volume.restrict (Ioi (0:ℝ))

private def weight (f : ℝ → ℝ) (s : ℝ) := ENNReal.ofReal (Real.exp (-s) * (1+f s))
private def law (f : ℝ → ℝ) := ν.withDensity (weight f)
private def embed (s : ℝ) : Cube Unit := fun _ =>
  ⟨Real.exp (-(max s 0)), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩

private lemma embed_meas : Measurable embed :=
  measurable_pi_iff.mpr fun _ =>
    ((measurable_id.max measurable_const).neg.exp).subtype_mk

private def read (z : Cube Unit) := -Real.log (z () : ℝ)
private lemma read_meas : Measurable read :=
  (measurable_subtypeVal.comp (measurable_pi_apply ())).log.neg

variable {f g : ℝ → ℝ}

private lemma read_law (f : ℝ → ℝ) : ((law f).map embed).map read = law f := by
  rw [Measure.map_map read_meas embed_meas]
  refine (Measure.map_congr (g:=id) ?_).trans Measure.map_id
  filter_upwards [(withDensity_absolutelyContinuous ν (weight f)).ae_le
    (ae_restrict_mem measurableSet_Ioi)] with s hs
  simp [read,embed,max_eq_left (show 0 ≤ s from le_of_lt hs)]

private lemma weight_meas (hf : AEMeasurable f ν) : AEMeasurable (weight f) ν := by
  unfold weight
  exact (measurable_id.neg.exp.aemeasurable.mul (aemeasurable_const.add hf)).ennreal_ofReal

private lemma rate_integrable (hf : AEMeasurable f ν) (hb : ∀ s > 0, |f s| ≤ 1)
    {r : ℝ} (hr : 1 ≤ r) : Integrable (fun s => Real.exp (-r*s) * (1+f s)) ν := by
  refine ((integrableOn_exp_neg_Ioi 0).mul_const (2:ℝ)).mono' ?_ ?_
  · exact (((measurable_const.mul measurable_id).exp.aemeasurable).mul
      (aemeasurable_const.add hf)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' : 0 < s := hs
  obtain ⟨hl,hu⟩ := abs_le.mp (hb s hs')
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (by linarith : 0 ≤ 1+f s)]
  exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) (by linarith)
    (by linarith) (Real.exp_pos _).le

private lemma law_finite (hf : AEMeasurable f ν) (hb : ∀ s > 0, |f s| ≤ 1) :
    IsFiniteMeasure (law f) := by
  apply isFiniteMeasure_withDensity
  simpa only [weight,neg_one_mul] using (rate_integrable hf hb le_rfl).lintegral_lt_top.ne

private lemma embedded_value (l : List Unit) {s : ℝ} (hs : 0 < s) :
    monomial l (embed s) = Real.exp (-s) ^ l.length := by
  induction l with
  | nil => simp [monomial]
  | cons i l ih =>
    change (coordinate i (embed s)) * (monomial l (embed s)) = _
    rw [ih,List.length_cons,pow_succ']
    simp [coordinate,embed,max_eq_left hs.le]

private lemma transformed (hf : AEMeasurable f ν) (hb : ∀ s > 0, |f s| ≤ 1)
    (l : List Unit) :
    (∫ x, monomial l x ∂(law f).map embed) =
      ∫ s in Ioi (0:ℝ), Real.exp (-((l.length:ℝ)+1)*s) * (1+f s) := by
  rw [integral_map embed_meas.aemeasurable (monomial l).continuous.aestronglyMeasurable,
    law,integral_withDensity_eq_integral_toReal_smul₀ (weight_meas hf)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hn : 0 ≤ 1+f s := by linarith [(abs_le.mp (hb s hs)).1]
  rw [weight,ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le hn),smul_eq_mul,
    embedded_value l hs,← Real.exp_natCast_mul,
    show -((l.length:ℝ)+1)*s = -s + l.length * (-s) by ring,Real.exp_add]
  ring

private lemma rate_equal (hf : AEMeasurable f ν) (hg : AEMeasurable g ν)
    (hb : ∀ s > 0, |f s| ≤ 1) (hc : ∀ s > 0, |g s| ≤ 1)
    {r : ℝ} (hr : 1 ≤ r) (h : ∀ T : ℝ, 0 < T →
      |∫ s in Ioc (0:ℝ) T, Real.exp (-r*s) * (f s-g s)| ≤ Real.exp (-r*T) / r) :
    (∫ s, Real.exp (-r*s) * (1+f s) ∂ν) = ∫ s, Real.exp (-r*s) * (1+g s) ∂ν := by
  let F (s : ℝ) := Real.exp (-r*s) * (f s-g s)
  have he (s : ℝ) : F s =
      Real.exp (-r*s) * (1+f s) - Real.exp (-r*s) * (1+g s) := by unfold F; ring
  have hi : Integrable F ν := by
    simp_rw [show F = _ from funext he]
    exact (rate_integrable hf hb hr).sub (rate_integrable hg hc hr)
  let S (n : ℕ) := Ioc (0:ℝ) (n:ℝ)
  have hu : (⋃ n, S n) = Ioi 0 := by
    ext s
    rw [mem_iUnion]
    exact ⟨fun ⟨_,h⟩ => h.1,fun hs => by
      obtain ⟨n,hn⟩ := exists_nat_gt s
      exact ⟨n,hs,hn.le⟩⟩
  have hm : Monotone S := fun _ _ hn => Ioc_subset_Ioc_right (Nat.cast_le.mpr hn)
  have hl := tendsto_setIntegral_of_monotone (f:=F) (μ:=volume) (fun _ => measurableSet_Ioc)
    hm (by rw [hu]; exact hi)
  rw [hu] at hl
  have hp : 0 < r := zero_lt_one.trans_le hr
  have ht : Tendsto (fun n : ℕ => Real.exp (-r*n) / r) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul,zero_div] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hp)).div_const r
  have hh := le_of_tendsto_of_tendsto hl.abs ht
    ((eventually_gt_atTop (0:ℕ)).mono fun n hn => h _ (by exact_mod_cast hn))
  have hz : (∫ s, F s ∂ν) = 0 := abs_nonpos_iff.mp hh
  apply sub_eq_zero.mp
  rw [← integral_sub (rate_integrable hf hb hr) (rate_integrable hg hc hr)]
  exact (integral_congr_ae (ae_of_all _ fun s => (he s).symm)).trans hz

end Time
open Time
variable {f g : ℝ → ℝ}

/-- The truncated comparison determines the functions up to Lebesgue null
sets, even without any continuity assumptions. -/
theorem time_ae (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hg : AEMeasurable g (volume.restrict (Ioi 0)))
    (hb : ∀ s > 0, |f s| ≤ 1) (hc : ∀ s > 0, |g s| ≤ 1)
    (h : ∀ T : ℝ, 0 < T → ∀ n : ℕ, |∫ s in Ioc (0:ℝ) T,
      Real.exp (-((n:ℝ)+1)*s) * (f s-g s)| ≤ Real.exp (-((n:ℝ)+1)*T) / ((n:ℝ)+1)) :
    f =ᵐ[volume.restrict (Ioi 0)] g := by
  have := law_finite hf hb
  have := law_finite hg hc
  have he : (law f).map embed = (law g).map embed := by
    apply cube_ext
    intro l
    rw [transformed hf hb l,transformed hg hc l]
    exact rate_equal hf hg hb hc (by simp) (fun T hT => h T hT l.length)
  have hh : law f = law g := by rw [← read_law f,← read_law g,he]
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite (weight_meas hf) (weight_meas hg)).mp hh,
    ae_restrict_mem measurableSet_Ioi] with s hs ht
  have hn (k : ℝ → ℝ) (hk : ∀ t > 0, |k t| ≤ 1) :
      0 ≤ Real.exp (-s) * (1+k s) :=
    mul_nonneg (Real.exp_pos _).le (by linarith [(abs_le.mp (hk s ht)).1])
  have hx := congrArg ENNReal.toReal hs
  rw [weight,weight,ENNReal.toReal_ofReal (hn f hb),ENNReal.toReal_ofReal (hn g hc)] at hx
  exact add_left_cancel (mul_left_cancel₀ (Real.exp_pos _).ne' hx)

theorem time_ext (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hg : AEMeasurable g (volume.restrict (Ioi 0)))
    (hb : ∀ s > 0, |f s| ≤ 1) (hc : ∀ s > 0, |g s| ≤ 1)
    (hr : ∀ t > 0, ContinuousWithinAt f (Ici t) t)
    (hr' : ∀ t > 0, ContinuousWithinAt g (Ici t) t)
    (h : ∀ T : ℝ, 0 < T → ∀ n : ℕ, |∫ s in Ioc (0:ℝ) T,
      Real.exp (-((n:ℝ)+1)*s) * (f s-g s)| ≤ Real.exp (-((n:ℝ)+1)*T) / ((n:ℝ)+1))
    (t : ℝ) (ht : 0 < t) : f t = g t := by
  have he := time_ae hf hg hb hc h
  refine tendsto_nhds_unique_of_frequently_eq
    ((hr t ht).mono Ioi_subset_Ici_self).tendsto
    ((hr' t ht).mono Ioi_subset_Ici_self).tendsto ?_
  intro hn
  obtain ⟨b,hb,hne⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
  have hz : volume (Ioo t b) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp he] with s hs hst
    exact hne hst (hs (ht.trans hst.1))
  rw [Real.volume_Ioo] at hz
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hb)).ne' hz

end Unified.Resolve
