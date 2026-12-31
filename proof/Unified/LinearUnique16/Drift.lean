import Unified.LinearUnique16.Budget
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16.Unique
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T t : ℝ≥0} {D : Set ℝ} {b c u v : ScalarField Ω} {L C M : ℝ} {A : Heat}
    {σ : Ω → ℝ≥0} {μ : Start Ω} {R R' : Source Ω} {f : ℝ → ℝ}

variable {a : ℝ≥0} {r : ℕ → ℝ≥0} {Q : Rows A} {g g' : Plane → ℝ}

lemma weighted_zero (Q : Rows A) (D : Set ℝ) (f : ℝ → ℝ) (g : Plane → ℝ) (p : Plane)
    (h : ¬p.1.toNNReal ≤ t) : weighted Q D f t g p = 0 := by
  simp only [weighted,propTest,ite_eq_right (fun he => h (le_of_eq he)),
    ite_eq_right (fun hl => h (le_of_lt hl)),zero_mul]

lemma weighted_integrable (hf : Measurable f) (hg : Measurable g) (hb : Budget Q T D f g)
    (t : ℝ≥0) : Integrable (weighted Q D f t g) (strip T D) := by
  obtain ⟨H,_,hfin,hH⟩ := hb
  have hm := weighted_meas Q D hf t hg
  refine ⟨hm.aestronglyMeasurable,?_⟩
  unfold HasFiniteIntegral
  rw [strip,lintegral_prod _ hm.eNorm.aemeasurable]
  exact lt_of_le_of_lt (lintegral_mono (hH t)) (lt_top_iff_ne_top.mpr hfin)

lemma weighted_eq (hD : MeasurableSet D) (Q : Rows A) (f : ℝ → ℝ)
    (g : Plane → ℝ) (ht : t ≤ T) :
    (∫ p, weighted Q D f t g p ∂strip t D) = ∫ p, weighted Q D f t g p ∂strip T D := by
  have he : strip t D = (strip T D).restrict (Prod.fst ⁻¹' Iic (t:ℝ)) := by
    rw [strip_eq hD,strip_eq hD,spaceTime_eq,spaceTime_eq,
      Measure.restrict_restrict (measurable_fst measurableSet_Iic),
      Measure.restrict_restrict (measurable_snd hD),
      Measure.restrict_restrict ((measurable_fst measurableSet_Iic).inter (measurable_snd hD))]
    congr 1
    ext p
    simp only [mem_inter_iff,mem_preimage,mem_Ioc,mem_Iic]
    grind [show (t:ℝ) ≤ T from NNReal.coe_le_coe.mpr ht]
  rw [he]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp =>
    weighted_zero Q D f g p fun h => hp (Real.toNNReal_le_iff_le_coe.mp h)

def late (a : ℝ≥0) := {p : Plane | a < p.1.toNNReal}
lemma late_meas (a : ℝ≥0) : MeasurableSet (late a) :=
  measurableSet_lt measurable_const (measurable_real_toNNReal.comp measurable_fst)

lemma short_bound (hf : Measurable f) (hg : Measurable g) {H : ℝ → ℝ≥0∞}
    (hH : ∀ t s, (∫⁻ y in D, ‖weighted Q D f t g (s,y)‖ₑ) ≤ H s)
    (a t T : ℝ≥0) :
    ‖∫ p in late a, weighted Q D f t g p ∂strip T D‖ₑ ≤
       ∫⁻ s in Ioo 0 (T:ℝ), if a < s.toNNReal ∧ s.toNNReal ≤ t then H s else 0 := by
  have hm := (weighted_meas Q D hf t hg).indicator (late_meas a)
  rw [← integral_indicator (late_meas a)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [strip,lintegral_prod _ hm.eNorm.aemeasurable]
  apply lintegral_mono
  intro s
  by_cases hs : a < s.toNNReal
  · have hx (y : ℝ) : (s,y) ∈ late a := hs
    simp only [indicator_of_mem (hx _),hs,true_and]
    by_cases ht : s.toNNReal ≤ t
    · rw [ite_eq_left ht]
      exact hH t s
    have hz (y : ℝ) : weighted Q D f t g (s,y) = 0 := weighted_zero Q D f g _ ht
    simp [ht,hz]
  · have hx (y : ℝ) : (s,y) ∉ late a := hs
    simp [indicator_of_notMem (hx _),hs]

lemma short_limit {H : ℝ → ℝ≥0∞} (hme : Measurable H)
    (hfin : (∫⁻ s in Ioo 0 (T:ℝ), H s) ≠ ∞) (hr : Tendsto r atTop (𝓝 a)) :
    Tendsto (fun n => ∫⁻ s in Ioo 0 (T:ℝ),
      if a < s.toNNReal ∧ s.toNNReal ≤ r n then H s else 0) atTop (𝓝 0) := by
  let K := fun n (s : ℝ) => if a < s.toNNReal ∧ s.toNNReal ≤ r n then H s else 0
  have hm (n) : Measurable (K n) :=
    Measurable.ite ((measurableSet_lt measurable_const measurable_real_toNNReal).inter
      (measurableSet_le measurable_real_toNNReal measurable_const)) hme measurable_const
  have hl (s) : Tendsto (fun n => K n s) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    by_cases h : a < s.toNNReal
    · filter_upwards [hr.eventually (gt_mem_nhds h)] with n hn
      exact (ite_eq_right (fun h' => (not_le.mpr hn) h'.2)).symm
    exact Eventually.of_forall fun n => (ite_eq_right (fun h' => h h'.1)).symm
  have hb (n s) : K n s ≤ H s := by
    unfold K
    split
    · exact le_rfl
    exact zero_le
  simpa only [lintegral_zero] using tendsto_lintegral_of_dominated_convergence
    (μ:=volume.restrict (Ioo 0 (T:ℝ))) (f:=fun _ => 0) H hm
    (fun n => ae_of_all _ (hb n)) hfin (ae_of_all _ hl)

lemma drift_late (hf : Measurable f) (hg : Measurable g) (hb : Budget Q T D f g)
    (hr : Tendsto r atTop (𝓝 a)) :
    Tendsto (fun n => ∫ p in late a, weighted Q D f (r n) g p ∂strip T D)
      atTop (𝓝 0) := by
  obtain ⟨H,hme,hfin,hH⟩ := hb
  have he : Tendsto (fun n => ‖∫ p in late a, weighted Q D f (r n) g p ∂strip T D‖ₑ)
      atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (short_limit hme hfin hr) (fun _ => zero_le) (fun n => short_bound hf hg hH a (r n) T)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def,toReal_eNorm,ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he

lemma drift_gap (hf : Measurable f) (hD : MeasurableSet D) (hg : Measurable g)
    (hg' : Measurable g') (hb : Budget Q T D f g) (hb' : Budget Q T D f g')
    (he : ∀ᵐ p ∂strip T D, p.1.toNNReal ≤ a → g p = g' p)
    (ht : ∀ n, r n ≤ T) (hr : Tendsto r atTop (𝓝 a)) :
    Tendsto (fun n => (∫ p, weighted Q D f (r n) g p ∂strip (r n) D) -
       ∫ p, weighted Q D f (r n) g' p ∂strip (r n) D) atTop (𝓝 0) := by
  have h := (drift_late hf hg hb hr).sub (drift_late hf hg' hb' hr)
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  have h1 := weighted_integrable hf hg hb (r n)
  have h2 := weighted_integrable hf hg' hb' (r n)
  rw [weighted_eq hD Q f g (ht n),weighted_eq hD Q f g' (ht n),← integral_sub h1 h2,
    ← integral_sub h1.integrableOn h2.integrableOn,← integral_indicator (late_meas a)]
  apply integral_congr_ae
  filter_upwards [he] with p hp
  by_cases hs : a < p.1.toNNReal
  · rw [indicator_of_mem (show p ∈ late a from hs)]
  rw [indicator_of_notMem (show p ∉ late a from hs)]
  simp only [weighted,hp (le_of_not_gt hs),sub_self]

lemma den_meas (hc : Multiplier F D c C) (hu : FieldL2 P F T u) (ω : Ω) :
    Measurable (den c u ω) :=
  (slice_meas (show Tail.Pred F c from hc.pred) ω).mul
    (slice_meas (show Tail.Pred F u from hu.pred) ω)

lemma den_l2 (hc : Multiplier F D c C) (hu : FieldL2 P F T u) :
    ∀ᵐ ω ∂P, MemLp (den c u ω) 2 (strip T D) := by
  filter_upwards [hu.mem] with ω hw
  refine (hw.mono_measure (strip_le T D)).of_le_mul (c:=C)
    (den_meas hc hu ω).aestronglyMeasurable ?_
  filter_upwards with p
  rw [den,norm_mul]
  exact mul_le_mul_of_nonneg_right (hc.bound _ _ _) (norm_nonneg _)

theorem drift_paths (hd : KernelDom Q) (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M)
    (hD : MeasurableSet D) (hc : Multiplier F D c C) (hu : FieldL2 P F T u)
    (hv : FieldL2 P F T v) (ha : Allowed P T D c u v f)
    (he : ∀ᵐ ω ∂P, ∀ᵐ p ∂strip T D, p.1.toNNReal ≤ σ ω → slice u ω p = slice v ω p) :
    ∀ᵐ ω ∂P, ∀ r : ℕ → ℝ≥0, (∀ n, r n ≤ T) → Tendsto r atTop (𝓝 (σ ω)) →
      Tendsto (fun n => (∫ p, slice (testField D Q f (r n) c u) ω p ∂strip (r n) D) -
       ∫ p, slice (testField D Q f (r n) c v) ω p ∂strip (r n) D) atTop (𝓝 0) := by
  have ha' : ∀ᵐ ω ∂P, MemLp f 2 (volume.restrict D) ∨
      (Integrable (den c u ω) (strip T D) ∧ Integrable (den c v ω) (strip T D)) := by
    rcases ha with h|h
    · exact ae_of_all _ fun _ => Or.inl h
    exact h.mono fun _ hw => Or.inr hw
  filter_upwards [he,ha',den_l2 hc hu,den_l2 hc hv] with ω hw hallow h1 h2 r ht hr
  have gu := den_meas hc hu ω
  have gv := den_meas hc hv ω
  have bu := budget hd hD hf hm gu h1 (hallow.imp_right And.left)
  have bv := budget hd hD hf hm gv h2 (hallow.imp_right And.right)
  exact drift_gap hf hD gu gv bu bv
    (hw.mono fun p hp hs => congrArg (slice c ω p * ·) (hp hs)) ht hr

end Unified.LinearInputs16.Unique
