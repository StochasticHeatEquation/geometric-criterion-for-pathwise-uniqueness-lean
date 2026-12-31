import OriginalCompare20
import Unified.BridgeField

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable TopologicalSpace SHEUnified.G20Cells
open Unified.Theory11
open scoped NNReal ENNReal Topology Classical
namespace SHEUnified.G20Desc.Back
variable {D : Finset ℤ} {α : Unified.Stable.Index} {L : Model D}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {Z : Ω → Cells D}
/-- A bounded absolutely continuous deterministic time weight. For the backward
semigroup test it is continued constantly after its terminal time. -/
structure Weight where
  f : ℝ≥0 → ℝ
  d : ℝ≥0 → ℝ
  mf : Measurable f
  B : ℝ
  pos : 0 < B
  bound : ∀ t, ‖f t‖ ≤ B
  di : ∀ t, IntegrableOn d (Ioc 0 t) clock
  ftc : ∀ s t, s ≤ t → (∫ u in Ioc s t, d u ∂clock) = f t - f s

variable {A : Type*} [MeasurableSpace A] {ν : Measure A} [SFinite ν]
  {r : A → ℝ≥0} {g : A → ℝ}

def acc (ν : Measure A) (r : A → ℝ≥0) (g : A → ℝ) (t : ℝ≥0) :=
  ∫ x in {x | r x ≤ t}, g x ∂ν

omit [SFinite ν] in
lemma Weight.mul_int (w : Weight) (hr : Measurable r) (hg : Integrable g ν) :
    Integrable (fun x => w.f (r x) * g x) ν := by
  refine (hg.norm.const_mul w.B).mono' (((w.mf.comp hr).aestronglyMeasurable).mul
    hg.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (w.bound _) (norm_nonneg _)

private lemma singleton_clock (s : ℝ≥0) : clock {s} = 0 := by
  apply nonpos_iff_eq_zero.mp
  exact (Measure.comap_apply_le _ _ (measurableSet_singleton _).nullMeasurableSet).trans
    (by simp)

/-- The cut uses ≤ on the atom side. There is no tacit continuity of the
cumulative path at a jump. Only the deterministic time measure is diffuse. -/
theorem Weight.ibp (w : Weight) (hr : Measurable r) (hg : Integrable g ν) (t : ℝ≥0) :
    IntegrableOn (fun s => w.d s * acc ν r g s) (Ioc 0 t) clock ∧
    (∫ s in Ioc 0 t, w.d s * acc ν r g s ∂clock) =
      w.f t * acc ν r g t - acc ν r (fun x => w.f (r x) * g x) t := by
  let W := clock.restrict (Ioc 0 t)
  let E := {z : ℝ≥0 × A | r z.2 ≤ z.1}
  let G := fun z : ℝ≥0 × A => w.d z.1 * g z.2
  have hm : MeasurableSet E := measurableSet_le (hr.comp measurable_snd) measurable_fst
  have hi : Integrable G (W.prod ν) := (w.di t).integrable.mul_prod hg
  have h := hi.indicator hm
  have e₁ : (fun s => ∫ x, E.indicator G (s,x) ∂ν) =
      fun s => w.d s * acc ν r g s := by
    funext s
    rw [acc,← integral_const_mul,← integral_indicator (measurableSet_le hr measurable_const)]
    rfl
  have e₂ : (fun x => ∫ s, E.indicator G (s,x) ∂W) =
      {x | r x ≤ t}.indicator (fun x => (w.f t - w.f (r x)) * g x) := by
    funext x
    have he : (fun s => E.indicator G (s,x)) =
        (Ici (r x)).indicator (fun s => w.d s * g x) := rfl
    have hzero : W {r x} = 0 :=
      le_antisymm ((Measure.restrict_le_self _).trans_eq (singleton_clock _)) bot_le
    rw [he,integral_indicator measurableSet_Ici,setIntegral_congr_set (Ioi_ae_eq_Ici' hzero).symm]
    dsimp only [W]
    rw [Measure.restrict_restrict measurableSet_Ioi]
    have hs : Ioi (r x) ∩ Ioc 0 t = Ioc (r x) t := by
      ext u
      exact ⟨fun hu => ⟨hu.1,hu.2.2⟩, fun hu => ⟨hu.1,bot_le.trans_lt hu.1,hu.2⟩⟩
    rw [hs,integral_mul_const]
    by_cases hx : r x ≤ t
    · rw [w.ftc _ _ hx,indicator_of_mem (show x ∈ {x | r x ≤ t} from hx)]
    simp [Ioc_eq_empty_of_le (le_of_not_ge hx),hx]
  rw [← e₁]
  refine ⟨h.integral_prod_left,?_⟩
  rw [← integral_prod _ h,integral_prod_symm _ h,e₂,
    integral_indicator (measurableSet_le hr measurable_const)]
  simp only [sub_mul]
  rw [integral_sub ((hg.const_mul _).integrableOn) (w.mul_int hr hg).integrableOn,
    integral_const_mul]
  rfl

def accum (b : ℝ≥0 → ℝ) (t : ℝ≥0) := ∫ s in Ioc 0 t, b s ∂clock

theorem Weight.drift (w : Weight) (t : ℝ≥0) {b : ℝ≥0 → ℝ}
    (hb : IntegrableOn b (Ioc 0 t) clock) :
    IntegrableOn (fun s => w.d s * accum b s) (Ioc 0 t) clock ∧
    (∫ s in Ioc 0 t, w.d s * accum b s ∂clock) =
      w.f t * accum b t - ∫ s in Ioc 0 t, w.f s * b s ∂clock := by
  let W := clock.restrict (Ioc 0 t)
  have e (g : ℝ≥0 → ℝ) (s : ℝ≥0) (hs : s ≤ t) :
      acc W id g s = accum g s := by
    have eq : {x : ℝ≥0 | id x ≤ s} ∩ Ioc 0 t = Ioc 0 s := by
      ext u
      exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans hs⟩⟩
    unfold acc W
    rw [Measure.restrict_restrict (measurableSet_le measurable_id measurable_const),
      eq,accum]
  obtain ⟨hi,he⟩ := w.ibp measurable_id hb.integrable t
  have he' : (fun s => w.d s * acc W id b s) =ᵐ[W] fun s => w.d s * accum b s := by
    filter_upwards [ae_restrict_mem (μ := clock) (s := Ioc 0 t) measurableSet_Ioc] with s hs
    rw [e _ _ hs.2]
  refine ⟨hi.integrable.congr he', (integral_congr_ae he'.symm).trans ?_⟩
  exact he.trans (by rw [e _ _ le_rfl,e _ _ le_rfl]; rfl)

def Weight.applyPath (w : Weight) (x : Trace) (t : ℝ≥0) :=
  w.f t * x t - accum (fun s => w.d s * x s) t

lemma Weight.path_int (w : Weight) {x : Trace} (hx : IsCadlag x) (t : ℝ≥0) :
    IntegrableOn (fun s => w.d s * x s) (Ioc 0 t) clock := by
  obtain ⟨C,hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hx
    (s := Icc 0 t) isCompact_Icc).exists_norm_le
  refine ((w.di t).integrable.norm.mul_const C).mono'
    ((w.di t).integrable.aestronglyMeasurable.mul
      hx.isRightContinuous.measurable.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC _ ⟨s,⟨hs.1.le,hs.2⟩,rfl⟩) (norm_nonneg _)

def Weight.variation (w : Weight) (T : ℝ≥0) :=
  w.B + ∫ s in Ioc 0 T, ‖w.d s‖ ∂clock

lemma Weight.variation_pos (w : Weight) (T : ℝ≥0) : 0 < w.variation T :=
  add_pos_of_pos_of_nonneg w.pos (integral_nonneg fun _ => norm_nonneg _)

lemma Weight.stability (w : Weight) {T t : ℝ≥0} {x y : Trace} {δ : ℝ}
    (hx : IsCadlag x) (hy : IsCadlag y) (hδ : 0 ≤ δ)
    (h : ∀ s ≤ T, |x s - y s| ≤ δ) (ht : t ≤ T) :
    |w.applyPath x t - w.applyPath y t| ≤ w.variation T * δ := by
  rw [applyPath,applyPath,sub_sub_sub_comm,← mul_sub,accum,accum,
    ← integral_sub (w.path_int hx t).integrable (w.path_int hy t).integrable,
    variation,add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul (w.bound _) (h _ ht) (abs_nonneg _) w.pos.le
  · have hD := (w.di t).integrable
    have hT := (w.di T).integrable
    have he : (∫ s in Ioc (0 : ℝ≥0) t, ‖w.d s‖ ∂clock) ≤
        ∫ s in Ioc (0 : ℝ≥0) T, ‖w.d s‖ ∂clock :=
      setIntegral_mono_set hT.norm (ae_of_all _ fun _ => norm_nonneg _)
        (ae_of_all _ fun _ hs => ⟨hs.1,hs.2.trans ht⟩)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he hδ)
    rw [← Real.norm_eq_abs,← integral_mul_const]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_ae (((w.path_int hx t).integrable.sub
        (w.path_int hy t).integrable).norm) (hD.norm.mul_const δ) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (h _ (hs.2.trans ht)) (norm_nonneg _)

theorem Weight.raw_formula (w : Weight) {ν : Measure Point} [SFinite ν] {k : Point → ℝ}
    (hn : Integrable k ν) (ha : Integrable k (intensity α)) (t : ℝ≥0) :
    raw α ν (fun p => w.f p.1 * k p) t = w.applyPath (raw α ν k) t := by
  obtain ⟨hx,he⟩ := w.ibp measurable_fst hn t
  obtain ⟨hy,hf⟩ := w.ibp measurable_fst ha t
  have hs : (∫ s in Ioc 0 t, w.d s * raw α ν k s ∂clock) =
      w.f t * raw α ν k t - raw α ν (fun p => w.f p.1 * k p) t := by
    change (∫ s in Ioc 0 t, w.d s * (acc ν Prod.fst k s -
      acc (intensity α) Prod.fst k s) ∂clock) = _
    simp only [mul_sub]
    rw [integral_sub hx.integrable hy.integrable,he,hf]
    unfold raw acc
    ring
  rw [applyPath,accum,hs,sub_sub_cancel]

/-- Integration by parts for a density coordinate satisfying the original
integral equation. No differentiability or bounded variation of the noise. -/
theorem Weight.coordinate (w : Weight) (t : ℝ≥0) {x b z : Trace}
    (hb : IntegrableOn b (Ioc 0 t) clock) (hz : IsCadlag z)
    (h : ∀ s ≤ t, x s = x 0 + accum b s + (z s - z 0)) :
    IntegrableOn (fun s => w.d s * x s + w.f s * b s) (Ioc 0 t) clock ∧
    w.f t * x t = w.f 0 * x 0 +
      (∫ s in Ioc 0 t, w.d s * x s + w.f s * b s ∂clock) +
      (w.applyPath z t - w.f 0 * z 0) := by
  obtain ⟨ha,he⟩ := w.drift t hb
  have hd := (w.di t).integrable.mul_const (x 0 - z 0)
  have hj := (w.path_int hz t).integrable
  have hf : IntegrableOn (fun s => w.f s * b s) (Ioc 0 t) clock :=
    w.mul_int measurable_id hb.integrable
  have eq : (fun s => w.d s * x s) =ᵐ[clock.restrict (Ioc 0 t)]
      fun s => w.d s * (x 0 - z 0) + w.d s * accum b s + w.d s * z s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [h s hs.2]
    ring
  have hi := ((hd.add ha.integrable).add hj).congr eq.symm
  refine ⟨hi.add hf.integrable,?_⟩
  have hda : Integrable (fun s => w.d s * (x 0 - z 0) + w.d s * accum b s)
      (clock.restrict (Ioc 0 t)) := hd.add ha.integrable
  rw [integral_add hi hf.integrable,integral_congr_ae eq,
    integral_add hda hj,integral_add hd ha.integrable,
    integral_mul_const,w.ftc 0 t bot_le,he,h t le_rfl,applyPath]
  unfold accum
  ring

variable {N : MarkedPRM α P F} {G : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ}

def Weight.field (w : Weight) (G : Ω × Point → ℝ) (z : Ω × Point) := w.f z.2.1 * G z

def Weight.transform (w : Weight) (I : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  w.applyPath (fun s => I s ω) t

lemma Weight.pred (w : Weight) (h : MarkedPredictable F G) :
    MarkedPredictable F (w.field G) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : ℝ≥0 × Ω => p.1) := by
    apply measurable_of_Ioi
    intro s
    convert measurableSet_predictable_Ioi_prod (𝓕 := F) (i := s) MeasurableSet.univ using 1
    ext p
    simp
  exact Measurable.mul (w.mf.comp (ht.comp measurable_fst)) h

omit [IsProbabilityMeasure P] in
lemma Weight.local_cost (w : Weight) (h : LocalCost α P G) :
    LocalCost α P (w.field G) := by
  let B := ENNReal.ofReal w.B
  let C := max (B ^ 2) B
  have hc : C ≠ ∞ := by unfold C B; finiteness
  intro T
  filter_upwards [h T] with ω hw
  unfold spent at *
  refine lt_of_le_of_lt (lintegral_mono (g := fun q => C * cost (G (ω,q))) ?_) ?_
  · intro q
    have he : ‖w.f q.1‖ₑ ≤ B := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (w.bound _)
    dsimp only [field,cost]
    rw [eNorm_mul,mul_min_of_nonneg _ _ bot_le]
    apply le_min
    · refine (min_le_left ..).trans ?_
      rw [mul_pow]
      exact mul_le_mul_left ((pow_le_pow_left₀ zero_le he 2).trans (le_max_left ..)) _
    · exact (min_le_right ..).trans (mul_le_mul_left (he.trans (le_max_right ..)) _)
  rw [lintegral_const_mul' _ _ hc]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) hw

lemma Weight.simple_formula (w : Weight) (N : MarkedPRM α P F) (h : SimpleWindow α F G) :
    ∀ᵐ ω ∂P, ∀ t, N.value (w.field G) t ω = w.transform (N.value G) t ω := by
  obtain ⟨A,hA⟩ := h.support
  obtain ⟨B,hB⟩ := h.bounded
  filter_upwards [N.sigmaFinite_ae,MarkedPRM.CountProof.N_fin N A] with ω hs he t
  have : SigmaFinite (N.N ω) := hs
  exact w.raw_formula (MarkedPRM.finite_section A h.pred hB hA ω he)
    (MarkedPRM.finite_section A h.pred hB hA ω A.finite) t

/-- Deterministic integration by parts, as an identity of the project's
full UCP stochastic integrals. The weight can be signed. -/
theorem Weight.stable (w : Weight) (hp : MarkedPredictable F G)
    (hc : LocalCost α P G) (hi : Unified.Stable.IsIntegral N (fun ω q => G (ω,q)) I)
    (ci : ∀ᵐ ω ∂P, IsCadlag (fun s => I s ω)) :
    Unified.Stable.IsIntegral N (fun ω q => w.field G (ω,q)) (w.transform I) := by
  let u := fun n => (commonSet α G (w.field G) n).indicator G
  have h := w.pred hp
  have hu : Approx α F G u := common_approx α hp h hp
    (fun z => le_add_of_nonneg_right (abs_nonneg _))
  have hv := common_approx α hp h h (fun z => le_add_of_nonneg_left (abs_nonneg _))
  have he (n : ℕ) : (commonSet α G (w.field G) n).indicator (w.field G) =
      w.field (u n) := by
    funext z
    by_cases hz : z ∈ commonSet α G (w.field G) n <;> simp [u,field,hz]
  have ht := (N.approx_iff hc hp hu I).mpr hi
  apply (N.approx_iff (w.local_cost hc) h hv (w.transform I)).mp
  intro T ε hε
  let δ := ε / w.variation T
  have hd : 0 < δ := div_pos hε (w.variation_pos T)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ht T δ hd)
    (fun _ => bot_le) ?_
  intro n
  apply measure_mono_ae
  filter_upwards [w.simple_formula N (hu.finite n),N.value_cadlag (hu.finite n),ci]
    with ω ef cu cy
  rintro ⟨t,hs,ht'⟩
  by_contra hbad
  have hbound (s) (hs : s ≤ T) : |N.value (u n) s ω - I s ω| ≤ δ :=
    le_of_not_gt fun q => hbad ⟨s,hs,q⟩
  rw [he n,ef] at ht'
  exact ht'.not_ge ((w.stability cu cy hd.le hbound hs).trans_eq
    (by rw [show δ = ε / w.variation T from rfl,← mul_div_assoc,
      mul_div_cancel_left₀ _ (w.variation_pos T).ne']))

#check Weight.ibp
#print axioms Weight.ibp
#check Weight.coordinate
#print axioms Weight.coordinate
#check Weight.stable
#print axioms Weight.stable

end SHEUnified.G20Desc.Back
end

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable TopologicalSpace SHEUnified.G20Cells
open Unified.Theory11
open scoped NNReal ENNReal Topology Classical
namespace SHEUnified.G20Desc.Back
variable {D : Finset ℤ} {α : Unified.Stable.Index} {L : Model D}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {Z : Ω → Cells D}

/-- Martingale testing on the original filtration without requiring a
particular pointwise version of the integral to be adapted. -/
structure EventMG (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (I : ℝ≥0 → Ω → ℝ) : Prop where
  int : ∀ t, Integrable (I t) P
  test : ∀ s t, s ≤ t → ∀ A, MeasurableSet[F s] A →
    (∫ ω in A, I s ω ∂P) = ∫ ω in A, I t ω ∂P

variable {N : MarkedPRM α P F} {G : Ω × Point → ℝ} {I J : ℝ≥0 → Ω → ℝ}

lemma EventMG.of_martingale (h : Martingale I F P) : EventMG P F I :=
  ⟨h.integrable,fun _ _ hst _ ha => h.setIntegral_eq hst ha⟩

lemma EventMG.martingale (h : EventMG P F I) (ha : StronglyAdapted F I) : Martingale I F P := by
  refine ⟨ha,?_⟩
  intro s t hst
  exact (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (h.int t)
    (fun _ _ _ => (h.int s).integrableOn) (fun A hA _ => h.test s t hst A hA)
    (ha s).aestronglyMeasurable).symm

omit [IsProbabilityMeasure P] in
lemma EventMG.congr (h : EventMG P F I) (e : ∀ t, I t =ᵐ[P] J t) : EventMG P F J := by
  refine ⟨fun t => (h.int t).congr (e t),?_⟩
  intro s t hst A ha
  rw [← integral_congr_ae (ae_restrict_of_ae (s := A) (e s)),h.test s t hst A ha,
    integral_congr_ae (ae_restrict_of_ae (s := A) (e t))]

omit [IsProbabilityMeasure P] in
lemma EventMG.sub (h : EventMG P F I) (k : EventMG P F J) : EventMG P F (I-J) := by
  refine ⟨fun t => (h.int t).sub (k.int t),?_⟩
  intro s t hst A ha
  simp only [Pi.sub_apply]
  rw [integral_sub (h.int s).integrableOn (k.int s).integrableOn,
    integral_sub (h.int t).integrableOn (k.int t).integrableOn,h.test s t hst A ha,
    k.test s t hst A ha]

lemma simple_event (N : MarkedPRM α P F) (h : SimpleWindow α F G) :
    EventMG P F (N.value G) :=
  (EventMG.of_martingale (N.process_martingale h.pred h.square)).congr
    (fun t => (N.value_ae h t).symm)

lemma local_one (h : Integrable G (P.prod (intensity α))) : LocalOne α P G := by
  intro T
  filter_upwards [h.prod_right_ae] with ω he
  exact (he.integrableOn).hasFiniteIntegral

lemma one_limit (N : MarkedPRM α P F) (h : MarkedPredictable F G)
    (hg : Integrable G (P.prod (intensity α))) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n => N.value (trunc (exhaustion α) Nat.cast G n) t ω)
      atTop (𝓝 (N.value G t ω)) := by
  have hl := local_one hg
  have hu := canonical h α
  filter_upwards [N.integrable_N h hl t,hl.integrable h t] with ω hn hi
  exact (hu.section_limit hn).sub (hu.section_limit hi)

/-- Fatou gives the L¹ bound before any adapted or complete version is chosen. -/
theorem one_int (N : MarkedPRM α P F) (h : MarkedPredictable F G)
    (hg : Integrable G (P.prod (intensity α))) (t : ℝ≥0) :
    Integrable (N.value G t) P := by
  let u := trunc (exhaustion α) Nat.cast G
  have hu : Approx α F G u := canonical h α
  have hm (n) := ((simple_event N (hu.finite n)).int t).aemeasurable
  have ht := one_limit N h hg t
  refine ⟨(aemeasurable_of_tendsto_metrizable_ae atTop hm ht).aestronglyMeasurable,?_⟩
  have hb (n : ℕ) : (∫⁻ ω, ‖N.value (u n) t ω‖ₑ ∂P) ≤
      2 * ∫⁻ z, ‖G z‖ₑ ∂P.prod (intensity α) := by
    obtain ⟨A,hA⟩ := (hu.finite n).support
    obtain ⟨B,hB⟩ := (hu.finite n).bounded
    have hp := (hu.finite n).pred
    refine le_trans ?_ (le_trans (N.raw_budget_lintegral A hp hB hA).le
      (mul_le_mul_right (lintegral_mono ?_) _))
    · apply lintegral_mono_ae
      filter_upwards [N.raw_abs_le A hp hB hA] with ω he
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (he t)
    · intro z
      change ‖u n z‖ₑ ≤ ‖G z‖ₑ
      rw [Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hu.dom n z)
  have hl := lintegral_liminf_le' (μ := P) (u := atTop)
    (f := fun n ω => ‖N.value (u n) t ω‖ₑ) (fun n => (hm n).eNorm)
  have hc : (∫⁻ ω, ‖N.value G t ω‖ₑ ∂P) ≤ _ := le_trans
    (lintegral_mono_ae (ht.mono fun ω e => (e.eNorm.liminf_eq.symm).le)) hl
  exact lt_of_le_of_lt (hc.trans (liminf_le_of_frequently_le'
    (Eventually.of_forall hb).frequently)) (ENNReal.mul_lt_top (by norm_num) hg.hasFiniteIntegral)

/-- Integrability of the positive variation gives domination for the full
sequence in each past-event test. -/
theorem one_event (N : MarkedPRM α P F) (h : MarkedPredictable F G)
    (hg : Integrable G (P.prod (intensity α))) : EventMG P F (N.value G) := by
  let u := trunc (exhaustion α) Nat.cast G
  have hu : Approx α F G u := canonical h α
  have hs (n) := simple_event N (hu.finite n)
  have hl := local_one hg
  have hp : MarkedPredictable F (fun z => |G z|) := continuous_abs.measurable.comp h
  have limit (t : ℝ≥0) (A : Set Ω) : Tendsto (fun n => ∫ ω in A, N.value (u n) t ω ∂P)
      atTop (𝓝 (∫ ω in A, N.value G t ω ∂P)) := by
    let S := {p : Point | p.1 ≤ t}
    have ms : MeasurableSet S := measurableSet_le measurable_fst measurable_const
    let c := fun ω => ∫ p in S, |G (ω,p)| ∂intensity α
    have ic : Integrable c P := by
      have hi := hg.abs.indicator (MeasurableSet.univ.prod ms)
      refine hi.integral_prod_left.congr (ae_of_all _ fun ω => ?_)
      rw [show c ω = ∫ p in S, |G (ω,p)| ∂intensity α from rfl,← integral_indicator ms]
      exact integral_congr_ae (ae_of_all _ fun p => by simp [indicator])
    let B := fun ω => N.value (fun z => |G z|) t ω + 2 * c ω
    have ib : Integrable B P := (one_int N hp hg.abs t).add (ic.const_mul 2)
    refine tendsto_integral_of_dominated_convergence B
      (fun n => ((hs n).int t).integrableOn.aestronglyMeasurable)
      ib.integrableOn (fun n => ae_restrict_of_ae ?_)
      (ae_restrict_of_ae (one_limit N h hg t))
    filter_upwards [N.integrable_N h hl t,hl.integrable h t] with ω hn hi
    have ub (ν : Measure Point) (hi' : IntegrableOn (fun p => G (ω,p)) S ν) :
        |∫ p in S, u n (ω,p) ∂ν| ≤ ∫ p in S, |G (ω,p)| ∂ν := by
      have hiu := hi'.integrable.abs.mono'
        (((hu.finite n).pred.measurable.comp measurable_prodMk_left).aestronglyMeasurable)
        (ae_of_all _ fun p => hu.dom n (ω,p))
      exact abs_integral_le_integral_abs.trans
        (integral_mono hiu.abs hi'.integrable.abs (fun p => hu.dom n (ω,p)))
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ((add_le_add (ub _ hn) (ub _ hi)).trans_eq ?_)
    change (∫ p in S, |G (ω,p)| ∂N.N ω) + c ω =
      ((∫ p in S, |G (ω,p)| ∂N.N ω) - c ω) + 2 * c ω
    ring
  refine ⟨one_int N h hg,?_⟩
  intro s t hst A ha
  exact tendsto_nhds_unique (limit s A)
    ((limit t A).congr fun n => ((hs n).test s t hst A ha).symm)

lemma square_event {H : Ω × Point → ℝ} (h : MarkedPredictable F H)
    (hs : MemLp H 2 (P.prod (intensity α)))
    (hi : Unified.Stable.IsIntegral N (fun ω q => H (ω,q)) I) :
    EventMG P F I := by
  have st : IsStoppingTime F (fun _ => (⊤ : WithTop ℝ≥0)) := by
    intro t
    simp
  let L : Localization α P F H :=
    ⟨fun _ _ => ⊤,fun _ => st,
      fun _ => stopped_memLp st hs,
      fun _ => ae_of_all _ fun _ => ⟨0,le_top⟩⟩
  exact (EventMG.of_martingale (N.process_martingale h hs)).congr
    (fun t => ((hi.localized_eq h L t).trans (N.localized_of_square h L hs t)).symm)

lemma split_cost (h : MarkedPredictable F G)
    (hb : (∫⁻ z, cost (G z) ∂P.prod (intensity α)) < ∞) :
    ∃ H : Ω × Point → ℝ, MarkedPredictable F H ∧ Integrable H (P.prod (intensity α)) ∧
    MemLp (G + H) 2 (P.prod (intensity α)) := by
  let E := {z : Ω × Point | ‖G z‖ₑ ^ 2 ≤ ‖G z‖ₑ}
  have he : MeasurableSet[F.predictable.prod inferInstance]
      {p : (ℝ≥0 × Ω) × ℝ × ℝ | (p.1.2,p.1.1,p.2) ∈ E} := by
    unfold MarkedPredictable at h
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact measurableSet_le (h.eNorm.pow_const 2) h.eNorm
  let H := -(Eᶜ.indicator G)
  have hp : MarkedPredictable F H := Measurable.neg (Measurable.indicator h he.compl)
  have hi : Integrable H (P.prod (intensity α)) := by
    refine ⟨hp.measurable.aestronglyMeasurable,lt_of_le_of_lt (lintegral_mono ?_) hb⟩
    intro z
    by_cases hz : z ∈ E
    · simp [H,hz]
    · simp only [H,Pi.neg_apply,indicator_of_mem (mem_compl hz),eNorm_neg]
      exact le_min (le_of_not_ge hz) le_rfl
  have hm : AEStronglyMeasurable (G + H) (P.prod (intensity α)) :=
    (h.measurable.add hp.measurable).aestronglyMeasurable
  refine ⟨H,hp,hi,(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr ?_⟩
  apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num) hm).mpr
  simp only [ENNReal.toReal_ofNat,ENNReal.rpow_two]
  refine lt_of_le_of_lt (lintegral_mono ?_) hb
  intro z
  dsimp only
  by_cases hz : z ∈ E
  · have hx : (G + H) z = G z := by simp [H,hz]
    rw [hx]
    exact le_min le_rfl hz
  simp [H,hz]

/-- No moment of any unbounded integrand other than the first moment of
its Lévy cost. No completeness or right continuity assumption on F. -/
theorem event_of_cost (h : MarkedPredictable F G)
    (hb : (∫⁻ z, cost (G z) ∂P.prod (intensity α)) < ∞)
    (hi : Unified.Stable.IsIntegral N (fun ω q => G (ω,q)) I) :
    EventMG P F I := by
  obtain ⟨H,hp,ho,hs⟩ := split_cost h hb
  have hv := (N.canonical_iff H _).mp (N.converges_one hp (local_one ho))
  have hc : LocalCost α P G := by
    have h' : Integrable (fun z => (cost (G z)).toReal) (P.prod (intensity α)) := by
      have hm := cost_cont.measurable.comp h.measurable
      refine ⟨hm.ennreal_toReal.aestronglyMeasurable,lt_of_le_of_lt (lintegral_mono ?_) hb⟩
      intro z
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    intro T
    filter_upwards [h'.prod_right_ae] with ω he
    refine lt_of_le_of_lt (lintegral_mono ?_) (he.integrableOn
      (s := {q : Point | q.1 ≤ T})).hasFiniteIntegral
    intro q
    dsimp only
    have hfin : cost (G (ω,q)) ≠ ∞ := by
      unfold cost
      exact ne_top_of_le_ne_top eNorm_ne_top (min_le_right ..)
    rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hfin]
  have hsum := square_event (N := N) (H := G + H) (Measurable.add h hp)
    hs (hi.add hv hc (local_one ho).localCost h hp)
  exact (hsum.sub (one_event N hp ho)).congr (fun t =>
    ae_of_all _ fun ω => add_sub_cancel_right _ _)

def keep (v : ℝ≥0) (G : Ω × Point → ℝ) (z : Ω × Point) :=
  if z.2.1 ≤ v then G z else 0

lemma keep_pred (h : MarkedPredictable F G) (v : ℝ≥0) :
    MarkedPredictable F (keep v G) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : ℝ≥0 × Ω => p.1) := by
    apply measurable_of_Ioi
    intro s
    convert measurableSet_predictable_Ioi_prod (𝓕 := F) (i := s) MeasurableSet.univ using 1
    ext p
    simp
  exact Measurable.ite (measurableSet_le (ht.comp measurable_fst) measurable_const)
    h measurable_const

lemma kept_primitive (v : ℝ≥0) (α : Unified.Stable.Index) (ν : Measure Point) (g : Point → ℝ)
    (n : ℕ) (t : ℝ≥0) :
    primitive α ν (fun q => if q.1 ≤ v then g q else 0) n t =
      primitive α ν g n (min t v) := by
  let A := {q : Point | q.1 ≤ v}
  have hm : MeasurableSet A := measurableSet_le measurable_fst measurable_const
  have e : (fun q : Point => clipMark n (if q.1 ≤ v then g q else 0)) =
      A.indicator (fun q => clipMark n (g q)) := by
    funext q
    by_cases h : q.1 ≤ v <;> simp [A,h,clipMark]
  have he : A ∩ ((exhaustion α n).carrier ∩ {q : Point | q.1 ≤ t}) =
      (exhaustion α n).carrier ∩ {q : Point | q.1 ≤ min t v} := by
    ext q
    simp only [A,mem_inter_iff,mem_ofPred_eq,le_min_iff]
    exact ⟨fun h => ⟨h.2.1,h.2.2,h.1⟩,fun h => ⟨h.2.2,h.1,h.2.1⟩⟩
  simp only [primitive,e,integral_indicator hm,Measure.restrict_restrict hm,he]

lemma event_to (v : ℝ≥0) (h : MarkedPredictable F G)
    (hb : (∫⁻ z, cost (keep v G z) ∂P.prod (intensity α)) < ∞)
    (hi : Unified.Stable.IsIntegral N (fun ω q => G (ω,q)) I) :
    EventMG P F (fun t => I (min t v)) := by
  apply event_of_cost (N := N) (keep_pred h v) hb
  intro T ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hi T ε hε)
    (fun _ => bot_le) ?_
  intro n
  apply measure_mono
  rintro ω ⟨t,ht,he⟩
  refine ⟨min t v,(min_le_left _ _).trans ht,?_⟩
  unfold keep at he
  rw [kept_primitive v α (N.N ω) (fun q => G (ω,q)) n t] at he
  exact he

theorem true_martingale (v : ℝ≥0) (h : MarkedPredictable F G)
    (hb : (∫⁻ z, cost (keep v G z) ∂P.prod (intensity α)) < ∞)
    (hi : Unified.Stable.IsIntegral N (fun ω q => G (ω,q)) I)
    {X : ℝ≥0 → Ω → ℝ} (ax : Adapted F X) (ix : Integrable (X 0) P)
    (he : ∀ᵐ ω ∂P, ∀ t ≤ v, X t ω = X 0 ω + I t ω) :
    Martingale (fun t => X (min t v)) F P := by
  have hx : StronglyAdapted F (fun t => X (min t v)) :=
    fun t => ((ax (min t v)).mono (F.mono (min_le_left _ _)) le_rfl).stronglyMeasurable
  have hI := event_to v h hb hi
  have h' : EventMG P F (fun t => X 0 + I (min t v)) := by
    refine ⟨fun t => ix.add (hI.int t),?_⟩
    intro s t hst A ha
    simp only [Pi.add_apply]
    rw [integral_add ix.integrableOn (hI.int s).integrableOn,
      integral_add ix.integrableOn (hI.int t).integrableOn,hI.test s t hst A ha]
  exact (h'.congr (J := fun t => X (min t v))
    (fun t => he.mono fun _ e => (e _ (min_le_right _ _)).symm)).martingale hx

#check event_of_cost
#print axioms event_of_cost
#check true_martingale
#print axioms true_martingale

end SHEUnified.G20Desc.Back
end

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable TopologicalSpace SHEUnified.G20Cells
open Unified.Theory11
open scoped NNReal ENNReal Topology Classical
namespace SHEUnified.G20Desc.Back
variable {D : Finset ℤ} {α : Unified.Stable.Index} {L : Model D}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {Z : Ω → Cells D}

variable {N : MarkedPRM α P F} {v : ℝ≥0} {X : Ω → VectorPath D} {a : Ω → State D}

lemma origin {G : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ} (h : MarkedPredictable F G)
    (hi : Unified.Stable.IsIntegral N (fun ω q => G (ω,q)) I) :
    ∀ᵐ ω ∂P, I 0 ω = 0 := by
  let u := trunc (exhaustion α) Nat.cast G
  have hu : Approx α F G u := canonical h α
  have ht := (N.canonical_iff G I).mpr hi
  have hm : TendstoInMeasure P (fun n => N.value (u n) 0) atTop (I 0) := by
    apply tendstoInMeasure_iff_dist.mpr
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ht 0 (ε/2) (half_pos hε)) (fun _ => bot_le) ?_
    intro n
    refine measure_mono fun ω hw => ⟨0,le_rfl,(half_lt_self hε).trans_le ?_⟩
    simpa only [mem_ofPred_eq,Real.dist_eq] using hw
  obtain ⟨k,_,he⟩ := hm.exists_seq_tendsto_ae
  have hz (n : ℕ) : N.value (u n) 0 =ᵐ[P] 0 := (N.value_ae (hu.finite n) 0).trans
    (N.process_zero (hu.finite n).pred (hu.finite n).square)
  filter_upwards [he,ae_all_iff.mpr hz] with ω hw e
  exact tendsto_nhds_unique hw
    (tendsto_const_nhds.congr (fun n => (e (k n)).symm))

lemma sum_integral {ι : Type*} (S : Finset ι) (G : ι → Ω × Point → ℝ)
    (I : ι → ℝ≥0 → Ω → ℝ) (h : ∀ i, MarkedPredictable F (G i))
    (c : ∀ i, LocalCost α P (G i))
    (e : ∀ i, Unified.Stable.IsIntegral N (fun ω q => G i (ω,q)) (I i)) :
    MarkedPredictable F (∑ i ∈ S, G i) ∧ LocalCost α P (∑ i ∈ S, G i) ∧
    Unified.Stable.IsIntegral N (fun ω q => (∑ i ∈ S, G i) (ω,q)) (∑ i ∈ S, I i) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨measurable_const,fun _ => ae_of_all _ fun _ => ?_,?_⟩
    · simp [spent]
    intro T ε hε
    have ez (n : ℕ) : clipMark n 0 = 0 := by simp [clipMark]
    have c : Tendsto (fun _ : ℕ => (0:ℝ≥0∞)) atTop (𝓝 0) := tendsto_const_nhds
    simpa [primitive,ez,hε.not_gt,hε.not_ge] using c
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact ⟨Measurable.add (h i) ih.1,(c i).add ih.2.1 (h i) ih.1,
      (e i).add ih.2.2 (c i) ih.2.1 (h i) ih.1⟩

abbrev Weights (D : Finset ℤ) := ↥D → Weight

def paired (W : Weights D) (X : Ω → VectorPath D) (s : ℝ≥0) (ω : Ω) :=
  ∑ i, (W i).f s * X ω s i

def amplitude (L : Model D) (W : Weights D) (X : Ω → VectorPath D)
    (ω : Ω) (s : ℝ≥0) (y : ℝ) :=
  ∑ i, if 0 < s ∧ y ∈ zone L i then
    (W i).f s * (L.e i * L.b (Function.leftLim (X ω) s i) / L.l) else 0

def bundle (L : Model D) (W : Weights D) (X : Ω → VectorPath D) :=
  ∑ i, (W i).field (rawSite L i X)

omit m in
theorem bundle_eq (L : Model D) (W : Weights D) (X : Ω → VectorPath D)
    (ω : Ω) (q : Point) :
    bundle L W X (ω,q) = amplitude L W X ω q.1 q.2.1 * max q.2.2 0 := by
  rw [bundle,Finset.sum_apply,amplitude,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold Weight.field rawSite place scalar erase active
  simp only [mem_ofPred_eq]
  by_cases hz : 0 < q.2.2
  · rw [max_eq_left hz.le]
    by_cases h : 0 < q.1 ∧ q.2.1 ∈ zone L i
    · simp only [ite_eq_left h,ite_eq_left (show 0 < q.1 ∧ q.2.1 ∈ zone L i ∧ 0 < q.2.2
        from ⟨h.1,h.2,hz⟩)]
      ring
    simp [hz,h]
  simp [hz,max_eq_right (le_of_not_gt hz)]

def clockMoment (α : Unified.Stable.Index) (P : Measure Ω) (v : ℝ≥0)
    (H : Ω → ℝ≥0 → ℝ → ℝ) :=
  ∫⁻ ω, ∫⁻ s in Ioc 0 v, ∫⁻ y, ‖H ω s y‖ₑ ^ α.val ∂volume ∂clock ∂P

theorem clock_cost {W : Weights D} (v : ℝ≥0) (hp : MarkedPredictable F (bundle L W X)) :
    (∫⁻ z, cost (keep v (bundle L W X) z) ∂P.prod (intensity α)) =
      Unified.BridgeScale.C α * clockMoment α P v (amplitude L W X) := by
  have hm := (keep_pred hp v).measurable
  rw [lintegral_prod (fun z => cost (keep v (bundle L W X) z))
    (cost_cont.measurable.comp hm).aemeasurable,clockMoment,
    ← lintegral_const_mul' _ _ (Unified.BridgeScale.C_lt_top α).ne]
  apply lintegral_congr
  intro ω
  let H := amplitude L W X
  have he : (fun q : Point => cost (keep v (bundle L W X) (ω,q))) =
      {q : Point | q.1 ≤ v}.indicator (fun q => cost (H ω q.1 q.2.1 * max q.2.2 0)) := by
    funext q
    by_cases h : q.1 ≤ v <;> simp [keep,h,H,bundle_eq]
  have hq : Measurable (fun p : Point => H ω p.1 p.2.1 * max p.2.2 0) := by
    simp only [H,← bundle_eq]
    exact hp.measurable.comp (measurable_const.prodMk measurable_id)
  rw [he,lintegral_indicator (measurableSet_le measurable_fst measurable_const)]
  exact spent_amplitude (H := H) α ω v hq

def Cancels (L : Model D) (W : Weights D) (v : ℝ≥0) :=
  ∀ x : State D, ∀ s ∈ Ioc 0 v,
    ∑ i, ((W i).d s * x i + (W i).f s * heat L x i) = 0

/-- This uses precisely the coordinate equations, and no weighted
stochastic product formula or linearity premise. -/
theorem backward_identity {W : Weights D}
    (hb : ∀ᵐ ω ∂P, ∀ i, ∀ t ≤ v, IntegrableOn
      (fun s => heat L (X ω s) i) (Ioc 0 t) clock)
    (hc : Cancels L W v)
    {I : ↥D → ℝ≥0 → Ω → ℝ}
    (hp : ∀ i, MarkedPredictable F (rawSite L i X))
    (hl : ∀ i, LocalCost α P (rawSite L i X))
    (hi : ∀ i, Unified.Stable.IsIntegral N (fun ω q => rawSite L i X (ω,q)) (I i))
    (ci : ∀ i, ∀ᵐ ω ∂P, IsCadlag (fun s => I i s ω))
    (eq : ∀ i, ∀ᵐ ω ∂P, SiteEq L i (↑(0:ℝ≥0)) (X ω) (fun s => I i s ω)) :
    MarkedPredictable F (bundle L W X) ∧
    ∃ J, Unified.Stable.IsIntegral N (fun ω q => bundle L W X (ω,q)) J ∧
      ∀ᵐ ω ∂P, ∀ t ≤ v, paired W X t ω = paired W X 0 ω + J t ω := by
  let K := fun i => (W i).transform (I i)
  obtain ⟨h,_,e⟩ := sum_integral Finset.univ (fun i => (W i).field (rawSite L i X)) K
    (fun i => (W i).pred (hp i)) (fun i => (W i).local_cost (hl i))
    (fun i => (W i).stable (hp i) (hl i) (hi i) (ci i))
  refine ⟨h,∑ i, K i,e,?_⟩
  filter_upwards [hb,ae_all_iff.mpr ci,ae_all_iff.mpr eq,
    ae_all_iff.mpr (fun i => origin (hp i) (hi i))] with ω hh hc' he hz t ht
  let drift := fun s i => (W i).d s * X ω s i + (W i).f s * heat L (X ω s) i
  have p (i : ↥D) : IntegrableOn (fun s => drift s i) (Ioc 0 t) clock ∧
      (W i).f t * X ω t i = (W i).f 0 * X ω 0 i +
        (∫ s in Ioc 0 t, drift s i ∂clock) + K i t ω := by
    have q := (W i).coordinate t (x := fun u => X ω u i) (hh i _ ht) (hc' i)
      (fun s _ => he i 0 s le_rfl bot_le)
    simp only [hz i,mul_zero,sub_zero] at q
    exact q
  have he' := Finset.sum_congr (rfl : (Finset.univ : Finset ↥D) = Finset.univ)
    (fun i _ => (p i).2)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← integral_finsetSum _ (fun i _ => (p i).1.integrable)] at he'
  have h0 : (∫ s in Ioc 0 t, ∑ i, drift s i ∂clock) = 0 := by
    refine (integral_congr_ae (g := fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hc _ _ ⟨hs.1,hs.2.trans ht⟩
  rw [h0,add_zero] at he'
  simpa only [paired,Finset.sum_apply] using he'

omit [IsProbabilityMeasure P] in
lemma paired_adapted (W : Weights D) (h : Adapted F (fun t ω => X ω t)) :
    Adapted F (paired W X) := by
  intro t
  let : MeasurableSpace Ω := F t
  exact Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.mul ((measurable_pi_apply i).comp (h t))

omit [IsProbabilityMeasure P] in
lemma paired_initial (W : Weights D) (hx : ∀ i, Integrable (fun ω => X ω 0 i) P) :
    Integrable (paired W X 0) P :=
  integrable_finsetSum _ (fun i _ => (hx i).const_mul _)

/-- Any version of the original coordinate solution in the project's full
integral sense. No martingale, stochastic isometry for this integrand or
weighted integral is included among the equation data. -/
structure Coordinates (L : Model D) (N : MarkedPRM α P F) (X : Ω → VectorPath D) : Prop where
  ad : Adapted F (fun t ω => X ω t)
  cad : ∀ᵐ ω ∂P, IsCadlag (X ω)
  sites : ∀ i, MarkedPredictable F (rawSite L i X) ∧ LocalCost α P (rawSite L i X) ∧
    ∃ I : ℝ≥0 → Ω → ℝ,
      Unified.Stable.IsIntegral N (fun ω q => rawSite L i X (ω,q)) I ∧
      (∀ᵐ ω ∂P, IsCadlag (fun s => I s ω)) ∧
      ∀ᵐ ω ∂P, SiteEq L i (↑(0:ℝ≥0)) (X ω) (fun s => I s ω)

theorem coordinates_of_marked [F.IsComplete P]
    (h : MarkedState L N (fun _ => ↑(0:ℝ≥0)) a X) :
    Coordinates L N X := by
  refine ⟨h.adapted,ae_of_all _ h.paths,fun i => ?_⟩
  obtain ⟨I,hi,_,ci,he⟩ := h.equation i
  exact ⟨hi.predictable,hi.localCost,I,hi.isIntegral,ae_of_all _ ci,he⟩

theorem Coordinates.backward {W : Weights D} (h : Coordinates L N X)
    (hb : ∀ᵐ ω ∂P, ∀ i, ∀ t ≤ v, IntegrableOn
      (fun s => heat L (X ω s) i) (Ioc 0 t) clock)
    (hc : Cancels L W v)
    (hx : ∀ i, Integrable (fun ω => X ω 0 i) P)
    (hclock : clockMoment α P v (amplitude L W X) < ∞) :
    (∃ J, Unified.Stable.IsIntegral N
      (fun ω q => amplitude L W X ω q.1 q.2.1 * max q.2.2 0) J ∧
      ∀ᵐ ω ∂P, ∀ t ≤ v, paired W X t ω = paired W X 0 ω + J t ω) ∧
      Martingale (fun t => paired W X (min t v)) F P := by
  choose I hi ci he using fun i => (h.sites i).2.2
  obtain ⟨hp,J,hj,eq⟩ := backward_identity (N := N) hb hc
    (fun i => (h.sites i).1) (fun i => (h.sites i).2.1) hi ci he
  have hv : (∫⁻ z, cost (keep v (bundle L W X) z) ∂P.prod (intensity α)) < ∞ :=
    (clock_cost v hp).trans_lt (ENNReal.mul_lt_top (Unified.BridgeScale.C_lt_top α) hclock)
  refine ⟨⟨J,?_,eq⟩,true_martingale v hp hv hj (paired_adapted W h.ad)
    (paired_initial W hx) eq⟩
  simp_rw [bundle_eq] at hj
  exact hj

#check backward_identity
#print axioms backward_identity
#check clock_cost
#print axioms clock_cost
#check coordinates_of_marked
#print axioms coordinates_of_marked
#check Coordinates.backward
#print axioms Coordinates.backward

end SHEUnified.G20Desc.Back
end

