import Unified.DotTakeover.EarlyWindowConditionalReader
import Unified.Local16.StrongSharedKernel

noncomputable section
open MeasureTheory MeasurableSpace Set Filter Topology ProbabilityTheory Unified Unified.Stable
open scoped ENNReal NNReal
namespace Unified.DotTakeover.EarlyWindow
open Group17.StableArray

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F)

def realFutureField (r : ℝ≥0) : MeasurableSpace Ω :=
  futureCounts D.count r ⊔ nulls P

theorem future_count_meas (r : ℝ≥0) (W : Window a) (hW : ∀ p ∈ W.carrier, r < p.1) :
    Measurable[realFutureField D r] (D.count W) := by
  apply (Measurable.of_comap_le (le_iSup
    (fun B : {B : Window a // ∀ p ∈ B.carrier, r < p.1} =>
      MeasurableSpace.comap (D.count B.val) inferInstance) ⟨W,hW⟩)).mono le_sup_left le_rfl

theorem future_restricted_meas (r : ℝ≥0) {B : Set Point} (hB : MeasurableSet B)
    (hfin : intensity a B ≠ ∞) :
    Measurable[realFutureField D r] (fun w => (D.N w).restrict (B ∩ {p | r<p.1})) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [Measure.restrict_apply hA]
  let W : Window a := ⟨A∩(B∩{p | r<p.1}),hA.inter (hB.inter (measurableSet_lt measurable_const measurable_fst)),
    ne_top_of_le_ne_top hfin (measure_mono (fun _ h => h.2.1))⟩
  exact meas_congr le_sup_right
    ((measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp (future_count_meas D r W (fun _ h => h.2.2)))
    ((D.version W).mono fun _ h => h.symm)

theorem future_primitive_meas (r : ℝ≥0) {H : Point → ℝ} (hm : Measurable H)
    (hpos : ∀ p, 0 ≤ H p) (hout : ∀ p, p.1 ≤ r → H p = 0) (n : ℕ) (t : ℝ≥0) :
    Measurable[realFutureField D r] (fun w => primitive a (D.N w) H n t) := by
  let B := (exhaustion a n).carrier ∩ {p : Point | p.1 ≤ t}
  have hb : MeasurableSet B := (exhaustion a n).measurable.inter (measurableSet_le measurable_fst measurable_const)
  have hfin : intensity a B ≠ ∞ := ne_top_of_le_ne_top (exhaustion a n).finite (measure_mono inter_subset_left)
  let G := fun p : Point => clipMark n (H p)
  have hg : Measurable G := by unfold G clipMark; fun_prop
  let R := {p : Point | r<p.1}
  have mR : MeasurableSet R := measurableSet_lt measurable_const measurable_fst
  have hg' : R.indicator G = G := by
    ext p
    by_cases hp : p ∈ R
    · exact indicator_of_mem hp _
    · simp [indicator_of_notMem hp,G,clipMark,hout p (le_of_not_gt hp)]
  have he (w : Ω) : (∫ p in B, G p ∂D.N w) =
      (∫⁻ p in B∩R, ENNReal.ofReal (G p) ∂D.N w).toReal := by
    rw [← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun p => clipMark_nonneg n (hpos p)) hg.aestronglyMeasurable,
      ← setIntegral_indicator mR,hg']
  have hm' : Measurable[realFutureField D r] (fun w => ∫ p in B, G p ∂D.N w) := by
    simp_rw [he]
    exact ((Measure.measurable_lintegral hg.ennreal_ofReal).comp
      (future_restricted_meas D r hb hfin)).ennreal_toReal
  exact hm'.sub measurable_const

private theorem completed_limit {G : MeasurableSpace Ω} (hg : @nulls Ω m P ≤ G)
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hf : ∀ n, Measurable[G] (f n))
    (hl : ∀ᵐ w ∂P, Tendsto (fun n => f n w) atTop (𝓝 (g w))) : Measurable[G] g := by
  let A := {w | Tendsto (fun n => f n w) atTop (𝓝 (g w))}
  have ha : MeasurableSet[G] A := by
    rw [← compl_compl A]
    exact (null_meas (m:=m) (P:=P) hg (ae_iff.mp hl)).compl
  have ht : Tendsto (fun n => A.indicator (f n)) atTop (𝓝 (A.indicator g)) := by
    refine tendsto_pi_nhds.mpr fun w => ?_
    by_cases hw : w ∈ A
    · simp only [indicator_of_mem hw]; exact hw
    · simp only [indicator_of_notMem hw]; exact tendsto_const_nhds
  apply meas_congr (m:=m) (P:=P) hg (measurable_of_tendsto_metrizable' _ (fun n => (hf n).indicator ha) ht)
  filter_upwards [hl] with w hw
  exact indicator_of_mem (show w ∈ A from hw) _

theorem future_integral_meas (r : ℝ≥0) {H : Point → ℝ} (hm : Measurable H)
    (hpos : ∀ p, 0 ≤ H p) (hout : ∀ p, p.1 ≤ r → H p = 0)
    {I : ℝ≥0 → Ω → ℝ} (hi : IsIntegral D (fun _ => H) I) (t : ℝ≥0) :
    Measurable[realFutureField D r] (I t) := by
  obtain ⟨j,_,hu⟩ := ucp_subsequence (P:=P) (T:=t)
    (f:=fun n s w => primitive a (D.N w) H n s) (g:=I) (hi t)
  refine completed_limit (P:=P) le_sup_right (fun i => future_primitive_meas D r hm hpos hout (j i) t) ?_
  filter_upwards [hu] with w hw
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  filter_upwards [hw] with i hi
  rw [Real.dist_eq]
  exact hi t le_rfl

private theorem replay_ucp_version {g : Ω × Point → ℝ} (hg : LocalCost a P g)
    (h : MarkedPredictable F g) :
    ∃ I : ℝ≥0 → Ω → ℝ, (∀ᵐ ω ∂P, IsCadlag (fun t => I t ω)) ∧
      IsIntegral D (fun ω p => g (ω,p)) I := by
  let u := trunc (exhaustion a) Nat.cast g
  let M (n : ℕ) := D.value (u n)
  have hu : Approx a F g u := canonical h a
  have hx : Unified.BridgeLimit.CauchyUCP P M := D.value_cross hg hu hu
  obtain ⟨φ,hφ,hcau⟩ := Unified.BridgeLimit.extract hx
  let I (t : ℝ≥0) (ω : Ω) := limUnder atTop (fun n => M (φ n) t ω)
  have ht : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n => M (φ n) t ω) atTop (𝓝 (I t ω)) := by
    filter_upwards [hcau] with ω hw t
    obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete ((hw t).cauchySeq (mem_Iic.mpr le_rfl))
    unfold I
    rw [hl.limUnder_eq]
    exact hl
  refine ⟨I,?_,(D.canonical_iff g I).mp (Unified.BridgeLimit.of_subsequence hx hφ ht)⟩
  have hc (n) : ∀ᵐ ω ∂P, IsCadlag (fun t => M (φ n) t ω) := D.value_cadlag (hu.finite _)
  filter_upwards [ae_all_iff.mpr hc,hcau,ht] with ω hw hk hω
  exact Unified.BridgeLimit.cadlag_of_uniform (f := fun n t => M (φ n) t ω) hw
    (fun T => (hk T).tendstoUniformlyOn_of_tendsto fun t _ => hω t)

private theorem replay_compensated_ucp {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ}
    (hi : Compensated D g I) : IsIntegral D (fun ω p => g (ω,p)) I := by
  obtain ⟨f,v,rfl,h,k,hv,L,M,hc,he,hi⟩ := hi
  obtain ⟨J,hj,hm⟩ := replay_ucp_version D L.cost_finite h
  have hn := hm.congr_path (cadlag_indistinguishable hj hc
    (fun t => (hm.localized_eq h L t).trans (he t).symm))
  have hy := (D.canonical_iff v _).mp (D.converges_one k hv)
  exact (Unified.Stable.IsIntegral.add (g := f) (f := v) hn hy L.cost_finite hv.localCost h k).congr_path
    (hi.mono fun _ hw t => (hw t).symm)

theorem future_box_meas (r s t : ℝ≥0) (hrs : r ≤ s) (x y : ℝ) :
    Measurable[realFutureField D r] (boxValue D s t x y) := by
  apply future_integral_meas D r (H:=boxMark s t x y)
    ((measurable_snd.comp measurable_snd).indicator
      (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioi))) ?_ ?_
      (replay_compensated_ucp D (g:=fun z => boxMark s t x y z.2) (I:=(exists_box D s t x y).choose)
        (exists_box D s t x y).choose_spec) t
  · intro p
    unfold boxMark
    apply indicator_nonneg
    intro q h; exact le_of_lt h.2.2
  · intro p hp
    unfold boxMark
    apply indicator_of_notMem
    intro h
    exact (not_lt_of_ge (hp.trans hrs)) h.1.1

theorem future_array_meas_real (r : ℝ≥0) :
    Measurable[realFutureField D r] (futureArray D r) := by
  have hx (i : Sheet .all) := future_box_meas D r (r+startQ i.1) (r+stopQ i.1)
    (le_self_add) i.1.2.1 i.1.2.2
  have hy (i : Address .all) := future_count_meas D r (shiftedWindow a r i) (fun p hp =>
    NNReal.coe_lt_coe.mp (lt_of_le_of_lt
      (le_add_of_nonneg_right (show 0 ≤ (i.1.1.1:ℝ) by exact_mod_cast i.property.1)) hp.1.1))
  let := realFutureField D r
  exact (measurable_pi_iff.mpr hx).prodMk (measurable_pi_iff.mpr fun i =>
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (hy i))

/-- Independence survives ambient null augmentation, even if the smaller
sigma-field itself does not contain a null cover. -/
private theorem completed_representative {G : MeasurableSpace Ω} {A : Set Ω}
    (hA : MeasurableSet[G ⊔ @nulls Ω m P] A) :
    ∃ B, MeasurableSet[G] B ∧ A =ᵐ[P] B := by
  let S : MeasurableSpace Ω := {
    MeasurableSet' := fun s => ∃ t, MeasurableSet[G] t ∧ s =ᵐ[P] t
    measurableSet_empty := ⟨∅,MeasurableSet.empty,.refl _ _⟩
    measurableSet_compl := by
      intro s h
      obtain ⟨t,ht,he⟩ := h
      exact ⟨tᶜ,ht.compl,he.mono fun _ h => not_congr h⟩
    measurableSet_iUnion := by
      intro s h
      choose t ht he using h
      refine ⟨⋃ i,t i,MeasurableSet.iUnion ht,?_⟩
      filter_upwards [ae_all_iff.mpr he] with w hw
      exact mem_iUnion.trans ((exists_congr hw).trans mem_iUnion.symm) }
  have hs : G ⊔ @nulls Ω m P ≤ S :=
    sup_le (fun s hs => ⟨s,hs,.refl _ _⟩) (generateFrom_le fun s hs =>
      ⟨∅,@MeasurableSet.empty _ G,by
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hs] with w hw
        exact iff_of_false hw (notMem_empty _)⟩)
  exact hs A hA

theorem future_array_indep_real (r : ℝ≥0) :
    Indep (F r) (MeasurableSpace.comap (futureArray D r) inferInstance) P := by
  apply indep_of_indep_of_le_right (m₂:=realFutureField D r) ?_ ((future_array_meas_real D r).comap_le)
  rw [Indep_iff]
  intro A B hA hB
  obtain ⟨C,hC,h⟩ := completed_representative (G:=futureCounts D.count r) hB
  rw [measure_congr (ae_eq_set_inter (show A =ᵐ[P] A from .refl _ _) h),measure_congr h]
  exact (Indep_iff _ _ _).mp (D.future r) _ _ hA hC

end Unified.DotTakeover.EarlyWindow
#print axioms Unified.DotTakeover.EarlyWindow.future_array_indep_real
