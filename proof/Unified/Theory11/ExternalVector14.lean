import Unified.Theory11.ExternalAtomic14
import Unified.Theory11.AtomicHilbertRateClock14
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

noncomputable section
open TopologicalSpace MeasureTheory Filter Set Unified.Stable Unified.Tail SHEClosed.Actual.Limit
open scoped NNReal ENNReal Topology RealInnerProductSpace Classical
namespace SHEG14.Selected
variable {Ω ι E : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {n : ℕ} {N : Ω → Measure Point} {c : Windows n → Ω → ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {H : ℝ≥0 → Ω → ℝ → E} {T : ℝ≥0} {M : ℝ≥0 → Ω → E} {b : HilbertBasis ι ℝ E}

def crop (n k : ℕ) (H : ℝ≥0 → Ω → ℝ → E) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  if (s,y,1/(n:ℝ)) ∈ spanningSets (rate n) k ∧ ‖H s ω y‖ ≤ (k:ℝ) then H s ω y else 0

def body (n k : ℕ) (H : ℝ≥0 → Ω → ℝ → E) (T : ℝ≥0) (ω : Ω) (q : Point) :=
  if q.2.2 = 1/(n:ℝ) ∧ q.1 ∈ Ioc (0:ℝ≥0) T then
    (1/(n:ℝ)) • crop n k H q.1 ω q.2.1 else 0

def vectorPiece (n : ℕ) (N : Ω → Measure Point) (H : ℝ≥0 → Ω → ℝ → E) (T : ℝ≥0)
    (k : ℕ) (t : ℝ≥0) (ω : Ω) :=
  (∫ q in {q : Point | q.1 ≤ t}, body n k H T ω q ∂N ω) -
  ∫ q in {q : Point | q.1 ≤ t}, body n k H T ω q ∂rate n

theorem crop_pred (p : Pred F H) (n k : ℕ) : Pred F (crop n k H) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have htime : Measurable (fun z : ℝ≥0 × Ω => z.1) :=
    SheTheorem.Picard.predictable_time (F := F)
  have ht : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => z.1.1) := htime.comp measurable_fst
  have hq : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => (z.1.1,z.2,1/(n:ℝ))) :=
    ht.prodMk (measurable_snd.prodMk measurable_const)
  unfold Pred at p
  exact Measurable.ite ((hq (measurableSet_spanningSets (rate n) k)).inter
    (measurableSet_le p.norm measurable_const)) p measurable_const

theorem crop_clock (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) (n k : ℕ) :
    ∀ᵐ ω ∂P, clock 2 0 T (crop n k H) ω ≠ ∞ := by
  filter_upwards [hf] with ω hω
  apply ne_top_of_le_ne_top hω
  exact clock_mono (by norm_num : (0:ℝ) ≤ 2)
    (fun s ω y => by unfold crop; split <;> simp) 0 T ω

theorem crop_error (p : Pred F H) (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) (n : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun k => clock 2 0 T (crop n k H - H) ω) atTop (𝓝 0) := by
  have hd (k) : Pred F (crop n k H - H) := Measurable.sub (crop_pred p n k) p
  filter_upwards [hf] with ω hw
  rw [prod_clock p] at hw
  simp_rw [fun k => prod_clock (hd k) 2 0 T ω]
  let ν := ((volume.restrict (Ioc ((0:ℝ≥0):ℝ) (T:ℝ))).prod (volume : Measure ℝ))
  let u (k : ℕ) (z : ℝ × ℝ) := ‖(crop n k H - H) z.1.toNNReal ω z.2‖ₑ ^ (2:ℝ)
  let v (z : ℝ × ℝ) := ‖H z.1.toNNReal ω z.2‖ₑ ^ (2:ℝ)
  have hu (k) : Measurable (u k) :=
    ((hd k).meas.comp ((measurable_const (a := ω)).prodMk (measurable_id : Measurable (id : ℝ × ℝ → ℝ × ℝ)))).eNorm.pow_const _
  have hb (k) : u k ≤ᵐ[ν] v := by
    filter_upwards with z
    simp only [u,v,Pi.sub_apply,crop]
    split <;> simp
  have ht : ∀ᵐ z ∂ν, Tendsto (fun k => u k z) atTop (𝓝 0) := by
    filter_upwards with z
    have he : (z.1.toNNReal,z.2,1/(n:ℝ)) ∈ ⋃ k, spanningSets (rate n) k := by
      rw [iUnion_spanningSets]; trivial
    obtain ⟨j,hj⟩ := mem_iUnion.mp he
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop j,
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
        (eventually_ge_atTop ‖H z.1.toNNReal ω z.2‖)] with k hk hk'
    have hc : crop n k H z.1.toNNReal ω z.2 = H z.1.toNNReal ω z.2 :=
      if_pos ⟨monotone_spanningSets _ hk hj, hk'⟩
    simp only [u, Pi.sub_apply, hc, sub_self, eNorm_zero]
    simp
  have h := tendsto_lintegral_of_dominated_convergence (μ:=ν) (f:=fun _ => 0) v hu hb hw ht
  simpa only [lintegral_zero] using h

theorem crop_probability (p : Pred F H) (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞)
    (n : ℕ) (d : ℝ≥0∞) (hd : 0 < d) :
    Tendsto (fun k => P {ω | d < clock 2 0 T (crop n k H - H) ω}) atTop (𝓝 0) := by
  let A (k : ℕ) := {ω | d < clock 2 0 T (crop n k H - H) ω}
  have hm k : MeasurableSet (A k) :=
    measurableSet_lt measurable_const ((show Pred F (crop n k H - H) from
      Measurable.sub (crop_pred p n k) p).clock 2 0 T)
  let f (k : ℕ) := (A k).indicator (fun _ => (1 : ℝ≥0∞))
  have he : ∀ᵐ ω ∂P, Tendsto (fun k => f k ω) atTop (𝓝 0) := by
    filter_upwards [crop_error p hf n] with ω hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hw.eventually (gt_mem_nhds hd)] with k hk
    exact (indicator_of_notMem (show ω ∉ A k from not_lt.mpr hk.le) _).symm
  have h := tendsto_lintegral_of_dominated_convergence (F:=f) (f:=fun _ => 0)
    (fun _ => (1:ℝ≥0∞)) (fun k => measurable_const.indicator (hm k))
    (fun k => ae_of_all _ fun ω => by by_cases h : ω ∈ A k <;> simp [f,h])
    (by simp) he
  simpa only [f,lintegral_indicator_const (hm _),one_mul,lintegral_zero] using h

theorem norm_body (hn : 0 < n) (H : ℝ≥0 → Ω → ℝ → E) (T : ℝ≥0) (k : ℕ) (ω : Ω)
    (z : Point) : ‖body n k H T ω z‖ ≤
      (spanningSets (rate n) k).indicator (fun _ => (k:ℝ)) z := by
  have h0 : 0 ≤ (spanningSets (rate n) k).indicator (fun _ => (k:ℝ)) z :=
    indicator_nonneg (fun _ _ => Nat.cast_nonneg k) _
  unfold body crop
  split_ifs with h h'
  · have hz : z ∈ spanningSets (rate n) k := by
      have e : (z.1,z.2.1,1/(n:ℝ)) = z := by rw [← h.1]
      exact (congrArg (fun p => p ∈ spanningSets (rate n) k) e).mp h'.1
    rw [indicator_of_mem hz,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (div_le_self zero_le_one
      (show 1 ≤ (n:ℝ) by exact_mod_cast (show 1 ≤ n from hn)))).trans h'.2
  · simpa only [smul_zero,norm_zero] using h0
  · simpa only [norm_zero] using h0

theorem body_integrable (hn : 0 < n) (p : Pred F H) (T : ℝ≥0) (ω : Ω)
    {ν : Measure Point} {k : ℕ} (hν : ν (spanningSets (rate n) k) ≠ ∞) :
    Integrable (body n k H T ω) ν := by
  have hm : Measurable (fun z : Point => crop n k H z.1 ω z.2.1) := by
    have ha := Measurable.mono (crop_pred p n k) (MeasurableSpace.prod_mono
      (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl
    have he : Measurable (fun z : Point => ((z.1, ω), z.2.1)) :=
      (measurable_fst.prodMk measurable_const).prodMk measurable_snd.fst
    exact ha.comp he
  have h : Measurable (body n k H T ω) := by
    exact Measurable.ite ((measurableSet_eq_fun measurable_snd.snd measurable_const).inter
      (measurable_fst measurableSet_Ioc)) ((measurable_const (a:=1/(n:ℝ))).smul hm) measurable_const
  exact ((integrableOn_const (C:=(k:ℝ)) hν).integrable_indicator
    (measurableSet_spanningSets (rate n) k)).mono' h.aestronglyMeasurable
      (ae_of_all _ (norm_body hn H T k ω))

theorem scalar_body (hn : 0 < n) (b : HilbertBasis ι ℝ E)
    (H : ℝ≥0 → Ω → ℝ → E) (T : ℝ≥0) (ω : Ω) (i : ι) {k l : ℕ} (hl : k ≤ l)
    (z : Point) (hz : z.2.2 = 1/(n:ℝ)) :
    piece (rate n) l (marksRead (fun s y => component b (crop n k H) i s ω y) T) z =
      inner ℝ (b i) (body n k H T ω z) := by
  have hb : |inner ℝ (b i) (body n k H T ω z)| ≤ (l:ℝ) := by
    have h := (component_le b (H:=fun _ (_ : Ω) _ => body n k H T ω z) i 0 ω 0).trans
      (norm_body hn H T k ω z)
    rw [Real.norm_eq_abs] at h
    exact h.trans (by
      by_cases hw : z ∈ spanningSets (rate n) k
      · rw [indicator_of_mem hw]; exact_mod_cast hl
      · rw [indicator_of_notMem hw]; positivity)
  have h : marksRead (fun s y => component b (crop n k H) i s ω y) T z =
      inner ℝ (b i) (body n k H T ω z) := by
    by_cases ht : z.1 ∈ Ioc (0:ℝ≥0) T <;>
      simp [marksRead,body,component,ht,hz,inner_smul_right,mul_comm]
  unfold piece
  by_cases hw : z ∈ spanningSets (rate n) l
  · rw [indicator_of_mem hw,h,min_eq_right (abs_le.mp hb).2,max_eq_right (abs_le.mp hb).1]
  have hk : z ∉ spanningSets (rate n) k := fun h => hw (monotone_spanningSets _ hl h)
  have he : body n k H T ω z = 0 := norm_eq_zero.mp (le_antisymm (by
    simpa only [indicator_of_notMem hk] using norm_body hn H T k ω z) (norm_nonneg _))
  rw [indicator_of_notMem hw,he,inner_zero_right]

theorem integral_body (hn : 0 < n) (p : Pred F H) (b : HilbertBasis ι ℝ E)
    (T t : ℝ≥0) (ω : Ω) (i : ι) {k l : ℕ} (hl : k ≤ l)
    {ν : Measure Point} (hν : ν (spanningSets (rate n) k) ≠ ∞)
    (hs : ∀ᵐ z ∂ν, z.2.2 = 1/(n:ℝ)) :
    (∫ z in {z : Point | z.1 ≤ t}, piece (rate n) l
      (marksRead (fun s y => component b (crop n k H) i s ω y) T) z ∂ν) =
      inner ℝ (b i) (∫ z in {z : Point | z.1 ≤ t}, body n k H T ω z ∂ν) := by
  have hI : Integrable (body n k H T ω) (ν.restrict {z : Point | z.1 ≤ t}) :=
    (body_integrable hn p T ω hν).integrableOn
  refine (integral_congr_ae ?_).trans ((innerSL ℝ (b i)).integral_comp_comm hI)
  filter_upwards [ae_restrict_of_ae hs] with z hz
  exact scalar_body hn b H T ω i hl z hz

open SHEUnified.G20Desc Unified.Theory14.Source in
theorem physical_support (hn : 0 < n) (law : Law n P F N c) :
    (∀ᵐ z ∂rate n, z.2.2 = 1/(n:ℝ)) ∧
      ∀ᵐ ω ∂P, ∀ᵐ z ∂N ω, z.2.2 = 1/(n:ℝ) := by
  have hm : MeasurableSet {z : Point | ¬ z.2.2 = 1/(n:ℝ)} :=
    (measurableSet_eq_fun measurable_snd.snd measurable_const).compl
  have selected (ν : Measure Point) :
      ∀ᵐ z ∂select (atomic auxIndex hn) ν, z.2.2 = 1/(n:ℝ) := by
    rw [ae_iff, selected_eval _ _ hm]
    have h : origin (atomic auxIndex hn) {z | ¬ z.2.2 = 1/(n:ℝ)} = ∅ := by
      ext z
      simp [origin,relabel,atomic]
    rw [h, measure_empty]
  constructor
  · rw [← atomic_rate auxIndex hn]
    exact selected (intensity auxIndex)
  · obtain ⟨R,hR,D',rain_eq,d,e,_⟩ := external_extension hn law
    apply (Projection.ae (mU := SHEUnified.G20Desc.ambient R)
      (R := SHEUnified.G20Desc.completedLaw R) d
      (B := fun ω => ∀ᵐ z ∂N ω, z.2.2 = 1/(n:ℝ))).mp
    filter_upwards [e] with z hz
    change N z.1 = select (atomic auxIndex hn) (@MarkedPRM.N (Ω × Cloud) (ambient R)
      auxIndex (completedLaw R) (SHEUnified.G20Desc.completed_probability (P := R))
      (usual (together F rainHistory) R) D' z) at hz
    rw [hz, rain_eq z]
    exact selected _

theorem vector_read (hn : 0 < n) (law : Law n P F N c) (p : Pred F H)
    (b : HilbertBasis ι ℝ E) (T : ℝ≥0) (k : ℕ) :
    HilbertRead n P N b (crop n k H) T (vectorPiece n N H T k) := by
  obtain ⟨hs,hN⟩ := physical_support hn law
  let A : Windows n := ⟨spanningSets (rate n) k,measurableSet_spanningSets _ _,
    (measure_spanningSets_lt_top _ _).ne⟩
  intro i R ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k] with l hl
  symm
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [law.version A,hN] with ω hω hν
  have hu : N ω (spanningSets (rate n) k) ≠ ∞ := by
    exact ne_of_eq_of_ne hω (ENNReal.natCast_ne_top _)
  rintro ⟨t,_,ht⟩
  rw [compensatedPiece,integral_body hn p b T t ω i hl hu hν,
    integral_body hn p b T t ω i hl (measure_spanningSets_lt_top _ _).ne hs,
    vectorPiece,inner_sub_right,sub_self,abs_zero] at ht
  exact hε.not_gt ht

variable [Countable ι]

theorem canonical_original (hn : 0 < n) (law : Law n P F N c) (p : Pred F H)
    (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) (u : HilbertRead n P N b H T M) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = canonical T M t ω := by
  obtain ⟨A,_,_,unique⟩ := external_physical hn law b p hf
  filter_upwards [unique M u,unique _ u.canonical] with ω he he' t
  exact (he t).symm.trans (he' t)

theorem vector_ucp (hn : 0 < n) (law : Law n P F N c) (p : Pred F H)
    (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) (u : HilbertRead n P N b H T M)
    (R : ℝ≥0) {l : ℝ} (hl : 0 < l) :
    Tendsto (fun k => P {ω | ∃ t ≤ R, ENNReal.ofReal l <
        ‖vectorPiece n N H T k t ω - M t ω‖ₑ}) atTop (𝓝 0) := by
  let V := vectorPiece n N H T
  have vv (k) : HilbertRead n P N b (crop n k H) T (V k) := vector_read hn law p b T k
  have hmax : Tendsto (fun k => P {ω | ENNReal.ofReal l <
      maximum 0 T (V k - M) ω}) atTop (𝓝 0) :=
    Noise.risk_limit (L:=ENNReal.ofReal (l^2))
      (R:=fun k d => P {ω | d < clock 2 0 T (crop n k H - H) ω})
      (ENNReal.ofReal_pos.mpr (pow_pos hl 2)).ne'
      (fun k d => (external_difference (r:=0) hn law (crop_pred p n k) p
        (crop_clock hf n k) hf (vv k) u).2 l hl d) (crop_probability p hf n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax
    (fun _ => bot_le) ?_
  intro k
  apply measure_mono_ae
  filter_upwards [canonical_original hn law p hf u,
    canonical_original hn law (crop_pred p n k) (crop_clock hf n k) (vv k)] with ω a c'
  rintro ⟨t,_,ht⟩
  change ENNReal.ofReal l < ‖V k t ω - M t ω‖ₑ at ht
  have h0 : (V k - M) 0 ω = 0 := by
    simp only [Pi.sub_apply,c' 0,a 0,canonical,if_true,sub_zero]
  by_cases he : t = 0
  · subst t
    change ENNReal.ofReal l < ‖(V k - M) 0 ω‖ₑ at ht
    rw [h0,eNorm_zero] at ht
    exact (not_lt_of_ge bot_le ht).elim
  simp only [c' t,a t,canonical,if_neg he] at ht
  have hb : ‖(V k - M) (min t T) ω - (V k - M) 0 ω‖ₑ ≤
      maximum 0 T (V k - M) ω := by
    refine le_iSup₂_of_le ((min t T : ℝ≥0):ℝ)
      ⟨NNReal.coe_le_coe.mpr bot_le,NNReal.coe_le_coe.mpr (min_le_right ..)⟩ ?_
    have htime (u : ℝ≥0) : (u : ℝ).toNNReal = u := by simp
    simp only [htime] <;> simp
  rw [h0,sub_zero] at hb
  exact ht.trans_le hb

theorem vector_exists (hn : 0 < n) (law : Law n P F N c) (p : Pred F H)
    (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) (b : HilbertBasis ι ℝ E) :
    ∃ M, HilbertRead n P N b H T M ∧ Noise.Estimates P F M H T 2 1 6400 ∧
      (∀ R : ℝ≥0, ∀ l : ℝ, 0 < l → Tendsto
        (fun k => P {ω | ∃ t ≤ R, ENNReal.ofReal l <
          ‖vectorPiece n N H T k t ω - M t ω‖ₑ}) atTop (𝓝 0)) ∧
      ∀ J, HilbertRead n P N b H T J → ∀ᵐ ω ∂P, ∀ t, M t ω = J t ω := by
  obtain ⟨M,u,est,uniq⟩ := external_physical hn law b p hf
  exact ⟨M,u,est,fun R _ hl => vector_ucp hn law p hf u R hl,uniq⟩

end SHEG14.Selected
