import Unified.LinearInputs16.Domain
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16.Unique
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T : ℝ≥0} {D : Set ℝ} {b c u v f : ScalarField Ω} {L C η : ℝ} {A : Heat}
    {σ ρ : Ω → ℝ≥0} {μ : Start Ω} {R R' : Source Ω}

lemma cutoff_level (a : ℝ≥0) (L C : ℝ) :
    ∃ η : ℝ, 0 < η ∧ noiseRate a L η + 2*C/η < 1 := by
  have h₁ : Tendsto (fun η => noiseRate a L η) atTop (𝓝 0) := by
    simpa only [noiseRate,mul_zero] using
      (tendsto_const_nhds (x:=Real.sqrt coeff * Real.sqrt (a:ℝ) * L)).mul
        (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4))
  have h₂ : Tendsto (fun η : ℝ => 2*C/η) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := h₁.add h₂
  rw [add_zero] at h
  exact ((eventually_gt_atTop 0).and (h.eventually (gt_mem_nhds zero_lt_one))).exists

lemma force_zero {x : ℝ≥0∞} {q : ℝ} (hf : x ≠ ∞) (hq : q < 1)
    (h : x ≤ ENNReal.ofReal q * x) : x = 0 := by
  by_contra hx
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal'] at he
  have hl : max q 0 < 1 := max_lt hq zero_lt_one
  exact (mul_lt_of_lt_one_left (ENNReal.toReal_pos hx hf) hl).not_ge he

lemma slice_zero [SFinite P] (hD : MeasurableSet D) (hf : FieldL2 P F T f)
    (hn : normη P T η (onD D f) = 0) :
    ∀ᵐ ω ∂P, slice f ω =ᵐ[strip T D] 0 := by
  have : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  rw [norm_eq (domain_pred hD hf.pred),eLpNorm_eq_zero_iff two_ne_zero] at hn
  have hd : ∀ᵐ p ∂strip T D, p.2 ∈ D := by
    rw [strip, Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Ioo.prod hD)).mono fun _ h => h.2
  filter_upwards [Measure.ae_ae_eq_curry_of_prod hn] with ω hw
  filter_upwards [hw.filter_mono (ae_mono (strip_le T D)),hd] with p he hp
  change w (η/2) p * D.indicator (f p.1.toNNReal ω) p.2 = 0 at he
  rw [indicator_of_mem hp] at he
  exact (mul_eq_zero.mp he).resolve_left (wp _ _).ne'

lemma restrict_zero [SFinite P] (B : Integral P F T) (ha : ScalarAdapted B) (Q : Rows A)
    (hD : MeasurableSet D) (hb : Multiplier F D b L) (hc : Multiplier F D c C)
    (hr : Restricted P F T D σ A c u v (B.vector (drive A T b (diffAt σ u v)) T))
    (hf : ∀ η : ℝ, 0 < η → energy P T η (diffAt σ u v) ≠ ∞) :
    ∀ᵐ ω ∂P, slice (diffAt σ u v) ω =ᵐ[strip T D] 0 := by
  obtain ⟨η,hη,hq⟩ := cutoff_level B.a L C
  let g := diffAt σ u v
  let y := onD D (K B Q b c (onD D g))
  obtain ⟨_,he,hk⟩ := linear_on_domain B ha Q hD hb hc hr.1
  have hf' : energy P T η (onD D g) ≠ ∞ :=
    ne_top_of_le_ne_top (hf η hη) (domain_energy P T η D g)
  have hle : energy P T η (onD D g) ≤ energy P T η y := by
    refine le_trans ?_ (domain_energy P T η D y)
    apply lintegral_mono_ae
    filter_upwards [hr.2,he] with ω hw hy
    obtain ⟨hw,hz,eq⟩ := hw
    have hx := hw.coeFn_toLp
    rw [eq] at hx
    have eq' := hx.symm.trans hz.coeFn_toLp
    rw [domain_cost T hD,domain_cost T hD]
    apply lintegral_mono_ae
    filter_upwards [eq',hy] with p hp hp'
    change slice g ω p = masked σ A c g _ ω p at hp
    change slice y ω p = value A c g _ ω p at hp'
    rw [hp,masked,← hp']
    split <;> simp
  refine slice_zero hD hr.1 (η:=η) (force_zero
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf') hq ?_)
  exact (ENNReal.rpow_le_rpow hle (by norm_num : (0:ℝ) ≤ 1/2)).trans (hk η hη hf')

def cut (σ : Ω → ℝ≥0) (f : ScalarField Ω) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  (min (liftTime σ ω) (energyStop f n ω)).untop
    ((min_le_left _ _).trans_lt (WithTop.coe_lt_top (σ ω))).ne

lemma cut_eq (σ : Ω → ℝ≥0) (f : ScalarField Ω) (n : ℕ) (ω : Ω) :
    liftTime (cut σ f n) ω = min (liftTime σ ω) (energyStop f n ω) :=
  WithTop.coe_untop _ _

lemma cut_le (σ : Ω → ℝ≥0) (f : ScalarField Ω) (n : ℕ) (ω : Ω) :
    cut σ f n ω ≤ σ ω := by
  apply WithTop.coe_le_coe.mp
  change liftTime (cut σ f n) ω ≤ liftTime σ ω
  rw [cut_eq]
  exact min_le_left _ _

lemma cut_stop [F.IsRightContinuous] (hs : IsStoppingTime F (liftTime σ))
    (hp : PredictableField F f) (n : ℕ) : IsStoppingTime F (liftTime (cut σ f n)) := by
  rw [funext (cut_eq σ f n)]
  exact hs.min (hp.isStoppingTime_energyStop n)

lemma source_le (h : ∀ ω, ρ ω ≤ σ ω) (hr : SameSource P D σ R R') :
    SameSource P D ρ R R' := by
  filter_upwards [hr] with ω he
  have hsub : Iic (ρ ω) ×ˢ D ⊆ Iic (σ ω) ×ˢ D :=
    fun _ h' => ⟨h'.1.trans (h ω),h'.2⟩
  rw [← Measure.restrict_restrict_of_subset hsub,he,Measure.restrict_restrict_of_subset hsub]

lemma path_finite (h : FieldL2 P F T f) : ∀ᵐ ω ∂P, pathEnergy f T ω ≠ ∞ := by
  filter_upwards [h.mem] with ω hm
  have he := hm.eLpNorm_lt_top.ne
  rw [norm_energy h.pred] at he
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] at he
  exact he rfl

lemma cut_cover (hf : FieldL2 P F T f) (hT : ∀ᵐ ω ∂P, σ ω ≤ T) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, cut σ f n ω = σ ω := by
  filter_upwards [path_finite hf,hT] with ω hw ht
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hw
  refine ⟨n,WithTop.coe_injective ?_⟩
  change liftTime (cut σ f n) ω = liftTime σ ω
  rw [cut_eq,min_eq_left]
  by_contra! h
  obtain ⟨s,hs,hns⟩ := (energyStop_lt_iff n ω (σ ω)).mp h
  exact hn.not_ge (hns.le.trans (pathEnergy_mono f ω (hs.le.trans ht)))

lemma cut_bound [IsProbabilityMeasure P] (σ : Ω → ℝ≥0) (n : ℕ)
    (hp : PredictableField F (diffAt (cut σ (u-v) n) u v)) (hη : 0 < η) :
    energy P T η (diffAt (cut σ (u-v) n) u v) ≠ ∞ := by
  let g := diffAt (cut σ (u-v) n) u v
  have h (ω : Ω) : cost T η (slice g ω) ≤ (n : ℝ≥0∞) := by
    have hx := stopped_pathEnergy_le (u-v) n ω
    have hm : Measurable (slice g ω) := slice_meas (show Tail.Pred F _ from hp) ω
    refine le_trans (b := ∫⁻ p, ‖slice g ω p‖ₑ ^ 2 ∂Clock.spaceTime T) ?_ ?_
    · rw [cost_eq, spaceTime_eq]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp'
      have hw : w η p ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hp'.1.le)
      exact mul_le_of_le_one_left zero_le (by simpa using ENNReal.ofReal_le_ofReal hw)
    · rw [Clock.spaceTime,lintegral_prod _ (hm.eNorm.pow_const (2:ℕ)).aemeasurable]
      refine le_trans ?_ ((lintegral_mono' (Measure.restrict_le_self
        (s:=Ioc (0:ℝ) (T:ℝ))) le_rfl).trans hx)
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      apply lintegral_mono
      intro x
      by_cases he : (s.toNNReal : WithTop ℝ≥0) ≤ liftTime (cut σ (u-v) n) ω
      · have hsn := (he.trans (le_of_eq (cut_eq σ (u-v) n ω))).trans (min_le_right ..)
        simp only [g,slice,diffAt,ite_eq_left he,zeroExtendField,ite_eq_left hs.1.le,
          stopField,ite_eq_left (And.intro (Real.toNNReal_pos.mpr hs.1) hsn),eNorm_pow,le_refl]
      · simp only [g,slice,diffAt,ite_eq_right he,eNorm_zero,zero_pow (by decide : 2 ≠ 0),zero_le]
  exact ne_top_of_le_ne_top (by simp : (∫⁻ _ : Ω, (n:ℝ≥0∞) ∂P) ≠ ∞)
    (lintegral_mono h)

theorem fields [IsProbabilityMeasure P] [F.IsRightContinuous] (B : Integral P F T)
    (ha : ScalarAdapted B) (Q : Rows A) (hD : MeasurableSet D)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C)
    (hs : IsStoppingTime F (liftTime σ)) (hT : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hR : SameSource P D σ R R')
    (hu : Group16Stop.Mild P F T D A μ R c u (B.vector (drive A T b u) T))
    (hv : Group16Stop.Mild P F T D A μ R' c v (B.vector (drive A T b v) T)) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂strip T D, p.1.toNNReal ≤ σ ω → slice u ω p = slice v ω p := by
  have g := hu.1.sub hv.1
  have e (n : ℕ) : ∀ᵐ ω ∂P, slice (diffAt (cut σ (u-v) n) u v) ω =ᵐ[strip T D] 0 := by
    have hs' := cut_stop hs g.pred n
    have hT' := hT.mono fun ω ht => (cut_le σ (u-v) n ω).trans ht
    have hr := linear_stop_restriction B A hb hc hs' hT' (source_le (cut_le _ _ _) hR) hu hv
    exact restrict_zero B ha Q hD hb hc hr (fun _ hη => cut_bound σ n (hu.1.stopped hv.1 hs').pred hη)
  filter_upwards [ae_all_iff.mpr e,cut_cover g hT] with ω he hw
  obtain ⟨n,hn⟩ := hw
  filter_upwards [he n] with p hp ht
  simp only [slice,diffAt,liftTime,hn,WithTop.coe_le_coe,ite_eq_left ht,Pi.sub_apply,
    Pi.zero_apply,sub_eq_zero] at hp
  exact hp

end Unified.LinearInputs16.Unique
