import Unified.Theory11.Layers
import Unified.Theory11.Simple
import Unified.BridgeFiniteIntegral
import Unified.BridgeEquality
import Unified.ClockTail

noncomputable section
open MeasureTheory Filter Set Unified.Stable Unified.Stable.MarkedPRM
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {D : Finset ℤ} {P : Model D}
    {N : MarkedPRM α μ F} {X Y : Ω → Path D} {τ : Ω → WithTop ℝ≥0}
    {s t T : ℝ≥0} {ε M : ℝ}

variable {g : Ω × Point → ℝ}

lemma section_int (A : Window α) (h : MarkedPredictable F g)
    (hS : ∀ z, z.2 ∉ A.carrier → g z = 0)
    (ω : Ω) (hb : ∃ B : ℝ, ∀ q, ‖g (ω,q)‖ ≤ B)
    {ν : Measure Point} (hn : ν A.carrier ≠ ∞) :
    Integrable (fun q ↦ g (ω,q)) ν := by
  obtain ⟨B,hB⟩ := hb
  have hm : Measurable (fun q ↦ g (ω,q)) := h.measurable.comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (A.carrier.indicator (fun _ ↦ B)) ν :=
    (integrable_indicator_iff A.measurable).mpr (integrableOn_const hn)
  refine hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
  by_cases hq : q ∈ A.carrier
  · simpa [hq] using hB q
  · simp [hq,hS (ω,q) hq]

/-- BridgeFiniteIntegral.integral_finite with sectionwise domination.
The L² convergence still uses the original unconditional square integral. -/
theorem integral_sections (D : MarkedPRM α μ F) (A : Window α)
    (h : MarkedPredictable F g)
    (hB : ∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ q, ‖g (ω,q)‖ ≤ B)
    (hS : ∀ z, z.2 ∉ A.carrier → g z = 0)
    (hf : MemLp g 2 (μ.prod (intensity α))) :
    (D.predictableIntegral h hf : Ω → ℝ) =ᵐ[μ] fun ω ↦
      (∫ q, g (ω,q) ∂D.N ω) - ∫ q, g (ω,q) ∂intensity α := by
  let S := range g ∪ {0}
  have h0 : (0 : ℝ) ∈ S := Or.inr rfl
  let u := SimpleFunc.approxOn g h.measurable S 0 h0
  have hnorm (z) (n) : ‖u n z‖ ≤ ‖g z‖ + ‖g z‖ :=
    SimpleFunc.norm_approxOn_zero_le h.measurable h0 z n
  have hp (n : ℕ) : MarkedPredictable F (u n) := by
    have he : u n = (SimpleFunc.approxOn id measurable_id S 0 h0 n).comp g h.measurable :=
      SimpleFunc.approxOn_comp measurable_id h.measurable h0 n
    rw [he, SimpleFunc.coe_comp]
    exact (SimpleFunc.measurable _).comp h
  have hsu (n) (z) (hz : z.2 ∉ A.carrier) : u n z = 0 :=
    norm_le_zero_iff.mp (by simpa [hS z hz] using hnorm z n)
  choose v hv hv' using fun n ↦ (Bridge.realizes_simple D A (u n) (hp n) (hsu n)).2
  let x : (elementary α μ F).topologicalClosure := ⟨hf.toLp _, h.mem_closure hf⟩
  have ht : Tendsto v atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    apply (SimpleFunc.tendsto_approxOn_range_Lp (by norm_num : (2:ℝ≥0∞) ≠ ∞)
      h.measurable hf).congr
    intro n
    exact Lp.ext ((SimpleFunc.memLp_approxOn_range h.measurable hf n).coeFn_toLp.trans (hv n).symm)
  obtain ⟨k,hk,hl⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((D.integralL2.continuous.tendsto x).comp ht)).exists_seq_tendsto_ae
  filter_upwards [hB,hl,ae_all_iff.mpr hv', CountProof.N_fin D A] with ω hb hω he hn
  have hs (N : Measure Point) (hN : N A.carrier ≠ ∞) :
      Tendsto (fun n ↦ ∫ q, u n (ω,q) ∂N) atTop (𝓝 (∫ q, g (ω,q) ∂N)) := by
    have hi := (section_int A h hS ω hb hN).norm
    refine tendsto_integral_of_dominated_convergence (fun q ↦ ‖g (ω,q)‖ + ‖g (ω,q)‖)
      (fun n ↦ ((Bridge.realizes_simple D A (u n) (hp n) (hsu n)).1 ω N hN).aestronglyMeasurable)
      (hi.add hi) (fun n ↦ ae_of_all _ fun q ↦ hnorm _ n) ?_
    filter_upwards with q
    exact SimpleFunc.tendsto_approxOn h.measurable h0 (subset_closure (Or.inl (mem_range_self _)))
  exact tendsto_nhds_unique hω ((((hs _ hn).sub (hs _ A.finite)).comp hk.tendsto_atTop).congr
    (fun i ↦ (he (k i)).symm))


theorem process_sections_ae (N : MarkedPRM α μ F) (A : Window α)
    (h : MarkedPredictable F g)
    (hB : ∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ q, ‖g (ω,q)‖ ≤ B)
    (hS : ∀ z, z.2 ∉ A.carrier → g z = 0)
    (h0 : ∀ z, z.2.1 = 0 → g z = 0)
    (hf : MemLp g 2 (μ.prod (intensity α))) (u : ℝ≥0) :
    N.process h hf u =ᵐ[μ] fun ω => raw α (N.N ω) (fun q => g (ω,q)) u := by
  let σ := fun _ : Ω => (u : WithTop ℝ≥0)
  have hσ : IsStoppingTime F σ := isStoppingTime_const F u
  have hs (z) (hz : z.2 ∉ A.carrier) : stopped σ g z = 0 := by
    simp [stopped, indicator,hS z hz]
  have hb : ∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ q, ‖stopped σ g (ω,q)‖ ≤ B := by
    filter_upwards [hB] with ω hw
    obtain ⟨b,hb⟩ := hw
    exact ⟨b,fun q => (norm_indicator_le_norm_self (s := untilSet σ) g (ω,q)).trans (hb q)⟩
  refine (N.process_ae h hf u).trans
    ((integral_sections N A (h.stopped hσ) hb hs (stopped_memLp hσ hf)).trans
      (ae_of_all _ fun ω => ?_))
  have eq : (fun q => stopped σ g (ω,q)) =
      {q : Point | q.1 ≤ u}.indicator (fun q => g (ω,q)) := by
    funext q
    rcases eq_or_ne q.1 0 with hq|hq
    · simp [stopped,indicator,h0 (ω,q) hq]
    · simp only [stopped,indicator,untilSet,σ,mem_ofPred_eq,WithTop.coe_le_coe,
        show 0 < q.1 from pos_of_ne_zero hq,true_and]
  dsimp only
  rw [eq,integral_indicator (measurableSet_le measurable_fst measurable_const),
    integral_indicator (measurableSet_le measurable_fst measurable_const)]
  rfl

theorem process_sections (N : MarkedPRM α μ F) (A : Window α)
    (h : MarkedPredictable F g)
    (hB : ∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ q, ‖g (ω,q)‖ ≤ B)
    (hS : ∀ z, z.2 ∉ A.carrier → g z = 0)
    (h0 : ∀ z, z.2.1 = 0 → g z = 0)
    (hf : MemLp g 2 (μ.prod (intensity α))) (Z : ℝ≥0 → Ω → ℝ)
    (hc : ∀ᵐ ω ∂μ, IsCadlag (fun u => Z u ω))
    (he : ∀ u, Z u =ᵐ[μ] N.process h hf u) :
    ∀ᵐ ω ∂μ, ∀ u, Z u ω = raw α (N.N ω) (fun q => g (ω,q)) u := by
  refine cadlag_indistinguishable (J := fun u ω => raw α (N.N ω) (fun q => g (ω,q)) u) hc ?_ ?_
  · filter_upwards [hB,CountProof.N_fin N A] with ω hb hn
    exact raw_cadlag_of_integrable (section_int A h hS ω hb hn)
      (section_int A h hS ω hb A.finite)
  exact fun u => (he u).trans (process_sections_ae N A h hB hS h0 hf u)

def box (P : Model D) (T : ℝ≥0) (ε M : ℝ) (i : ↥D) : Set Point :=
  Ioc 0 T ×ˢ Ico (cell P i) (cell P i + P.l) ×ˢ Ioc ε M

def cellWindow (P : Model D) (α : Index) (T : ℝ≥0) (M : ℝ) (i : ↥D)
    (hε : 0 < ε) : Window α where
  carrier := box P T ε M i
  measurable := measurableSet_Ioc.prod (measurableSet_Ico.prod measurableSet_Ioc)
  finite := by
    have hz : marks α (Ioc ε M) < ∞ := by
      apply lt_of_le_of_lt (measure_mono Ioc_subset_Ioi_self)
      rw [marks_above α hε]
      exact ENNReal.ofReal_lt_top
    rw [box,intensity_rectangle,Real.volume_Ico,← show clock = (volume : Measure ℝ).comap NNReal.toReal from rfl,
      clock_Ioc (show (0:ℝ≥0) ≤ T from bot_le)]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hz)).ne

def amp (P : Model D) (i : ↥D) (x : Path D) (u : ℝ≥0) :=
  P.e i * P.b (pre x u i)

lemma amp_bound (P : Model D) (i : ↥D) {x : Path D} (hx : IsCadlag x) (T : ℝ≥0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Ioc 0 T, ‖amp P i x u‖ ≤ B := by
  obtain ⟨K,hK⟩ := P.lip
  let f : State D → ℝ := fun a => ‖P.e i * P.b (a i)‖
  have hc : Continuous f :=
    (continuous_const.mul (hK.continuous.comp (continuous_apply i))).norm
  have hd := hx.continuous_comp₂ (φ := fun a _ => f a) hx
    (hc.comp continuous_fst)
  obtain ⟨B,hB⟩ := (isBounded_image_of_isCadlag_of_isCompact hd
    (isCompact_Icc (a := (0:ℝ≥0)) (b := T))).bddAbove
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro u hu
  have : NeBot (𝓝[<] u) := nhdsLT_neBot_of_exists_lt ⟨0,hu.1⟩
  apply le_of_tendsto (hc.continuousAt.tendsto.comp (hx.tendsto_nhdsLT_leftLim u))
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact le_trans (hB ⟨v,⟨bot_le,(show v < u from hv).le.trans hu.2⟩,rfl⟩) (le_max_left _ _)



def kernel (P : Model D) (ε M : ℝ) (i : ↥D) (x : Path D) (u : ℝ≥0) (q : Point) :=
  noise P 0 u ε M i (fun r => pre x r.1 i) q

lemma intensity_kernel (P : Model D) (α : Index) (ε M : ℝ) (i : ↥D)
    (x : Path D) (u : ℝ≥0) :
    (∫ q, kernel P ε M i x u q ∂intensity α) =
      ∫ v in Ioc 0 u, (∫ z in Ioc ε M, z ∂marks α) * amp P i x v ∂clock := by
  let f := (Ioc 0 u).indicator (amp P i x)
  let g := (Ico (cell P i) (cell P i + P.l)).indicator (fun _ => (1 : ℝ))
  let k := (Ioc ε M).indicator (fun z => z)
  have he : kernel P ε M i x u = fun q => (f q.1 * (g q.2.1 * k q.2.2)) / P.l := by
    funext q
    simp only [kernel,noise,f,g,k,indicator,amp]
    by_cases ha : q.1 ∈ Ioc 0 u <;> by_cases hb : q.2.1 ∈ Ico (cell P i) (cell P i + P.l) <;>
      by_cases hc : q.2.2 ∈ Ioc ε M <;> simp [ha,hb,hc]
  rw [he,integral_div,intensity,integral_prod_mul f (fun p : ℝ × ℝ => g p.1 * k p.2),
    integral_prod_mul g k,integral_const_mul]
  unfold f g k
  rw [integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ico,
    integral_indicator measurableSet_Ioc,setIntegral_const]
  simp only [smul_eq_mul,mul_one,Measure.real,Real.volume_Ico,add_sub_cancel_left,
    ENNReal.toReal_ofReal P.hl.le]
  change (∫ v in Ioc 0 u, amp P i x v ∂clock) * (P.l * _) / P.l = _
  field_simp [P.hl.ne']

lemma amp_int (hε : 0 < ε) (hM : ε < M) (i : ↥D)
    (hp : MarkedPredictable F (field P 0 T ε M i X)) {ω : Ω} (hx : IsCadlag (X ω)) :
    IntegrableOn (amp P i (X ω)) (Ioc 0 T) clock := by
  have hm : Measurable (fun v : ℝ≥0 => field P 0 T ε M i X (ω,v,cell P i,M) * P.l / M) :=
    ((hp.measurable.comp (measurable_const.prodMk
      (measurable_id.prodMk measurable_const))).mul_const _).div_const _
  obtain ⟨B,_,hb⟩ := amp_bound P i hx T
  apply (integrableOn_const (μ := clock) (s := Ioc 0 T) (C := B)
    (by rw [clock_Ioc (show (0:ℝ≥0) ≤ T from bot_le)]; finiteness)).mono'
  · apply hm.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hc : cell P i ∈ Ico (cell P i) (cell P i + P.l) := ⟨le_rfl,lt_add_of_pos_right _ P.hl⟩
    have hz : M ∈ Ioc ε M := ⟨hM,le_rfl⟩
    simp only [field,noise,hv,hc,hz,and_self,ite_true,amp]
    field_simp [P.hl.ne',(hε.trans hM).ne']
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv using hb v hv



def speed (P : Model D) (α : Index) (ε M : ℝ) (x : Path D) (i : ↥D) (v : ℝ≥0) :=
  drift P (compensation α M) (x v) i - (∫ z in Ioc ε M, z ∂marks α) * amp P i x v

def Balance (P : Model D) (α : Index) (ε M : ℝ) (x : Path D)
    (ν : Measure Point) (U : ℝ≥0) (i : ↥D) : Prop :=
  IntegrableOn (speed P α ε M x i) (Ioc 0 U) clock ∧
  ∀ u ≤ U, x u i = x 0 i + (∫ v in Ioc 0 u, speed P α ε M x i v ∂clock) +
    ∫ q, kernel P ε M i x u q ∂ν

omit [IsProbabilityMeasure μ] in
theorem cell_domination (P : Model D) (α : Index) (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0)
    (hε : 0 < ε) (hM : ε < M) (i : ↥D) (hpath : ∀ᵐ ω ∂μ, IsCadlag (X ω)) :
    let g := stopped τ (field P 0 T ε M i X)
    let A := cellWindow P α T M i hε
    (∀ z, z.2 ∉ A.carrier → g z = 0) ∧
    (∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ q, ‖g (ω,q)‖ ≤ B) ∧
    (∀ z, z.2.1 = 0 → g z = 0) := by
  let g := stopped τ (field P 0 T ε M i X)
  let A := cellWindow P α T M i hε
  have hs (z : Ω × Point) (hz : z.2 ∉ A.carrier) : g z = 0 := by
    change ¬ (z.2.1 ∈ Ioc 0 T ∧ z.2.2.1 ∈ Ico (cell P i) (cell P i + P.l) ∧
      z.2.2.2 ∈ Ioc ε M) at hz
    simp only [g,stopped,indicator,field,noise,ite_eq_right hz,ite_self]
  have hb : ∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ q, ‖g (ω,q)‖ ≤ B := by
    filter_upwards [hpath] with ω hw
    obtain ⟨B,hB,hb⟩ := amp_bound P i hw T
    have hm := hε.trans hM
    have hl := P.hl
    refine ⟨B * M / P.l,?_⟩
    intro q
    by_cases hq : q ∈ A.carrier
    · apply (norm_indicator_le_norm_self (s := untilSet τ) (field P 0 T ε M i X) (ω,q)).trans
      change q.1 ∈ Ioc 0 T ∧ q.2.1 ∈ Ico (cell P i) (cell P i + P.l) ∧
        q.2.2 ∈ Ioc ε M at hq
      simp only [field,noise,ite_eq_left hq,norm_div,norm_mul,Real.norm_eq_abs,
        abs_of_pos hl,abs_of_pos (hε.trans hq.2.2.1)]
      rw [← abs_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul (hb _ hq.1) hq.2.2.2
        (hε.trans hq.2.2.1).le hB) hl.le
    · rw [hs (ω,q) hq,norm_zero]
      positivity
  have h0 (z : Ω × Point) (hz : z.2.1 = 0) : g z = 0 :=
    hs z (fun hz' => hz'.1.1.ne hz.symm)
  exact ⟨hs,hb,h0⟩

/-- The original L² integral on one site, simultaneously up to any
observation time not exceeding the stopping time, including its endpoint. -/
theorem coordinate_integral (hε : 0 < ε) (hM : ε < M) (i : ↥D)
    (hpath : ∀ᵐ ω ∂μ, IsCadlag (X ω)) (hstop : IsStoppingTime F τ)
    (hp : MarkedPredictable F (field P 0 T ε M i X))
    (hg : MemLp (field P 0 T ε M i X) 2 (μ.prod (intensity α)))
    (Z : ℝ≥0 → Ω → ℝ) (hc : ∀ᵐ ω ∂μ, IsCadlag (fun u => Z u ω))
    (he : ∀ u, Z u =ᵐ[μ] N.process (hp.stopped hstop) (stopped_memLp hstop hg) u) :
    ∀ᵐ ω ∂μ, ∀ U ≤ T, (U : WithTop ℝ≥0) ≤ τ ω →
      ∀ u ≤ U, Z u ω = (∫ q, kernel P ε M i (X ω) u q ∂N.N ω) -
        ∫ v in Ioc 0 u, (∫ z in Ioc ε M, z ∂marks α) * amp P i (X ω) v ∂clock := by
  let g := stopped τ (field P 0 T ε M i X)
  let A := cellWindow P α T M i hε
  obtain ⟨hs,hb,h0⟩ := cell_domination P α T τ hε hM i hpath
  have hr := process_sections N A (hp.stopped hstop) hb hs h0
    (stopped_memLp hstop hg) Z hc he
  filter_upwards [hr] with ω hraw U hT hτ u hu
  have ek : {q : Point | q.1 ≤ u}.indicator (fun q => g (ω,q)) = kernel P ε M i (X ω) u := by
    funext q
    by_cases ht : q.1 ≤ u
    · rw [indicator_of_mem (show q ∈ {p : Point | p.1 ≤ u} from ht)]
      by_cases hz : 0 < q.1
      · have ht' : (ω,q) ∈ untilSet τ := ⟨hz,(WithTop.coe_le_coe.mpr (ht.trans hu)).trans hτ⟩
        simp [g,stopped,ht',field,kernel,noise,hz,ht,ht.trans (hu.trans hT)]
      · simp [g,stopped,indicator,field,kernel,noise,hz]
    · simp [ht,kernel,noise]
  have hm : MeasurableSet {q : Point | q.1 ≤ u} := measurableSet_le measurable_fst measurable_const
  have eq := hraw u
  rw [raw,← integral_indicator hm,← integral_indicator hm,ek,intensity_kernel] at eq
  exact eq

theorem layer_balance (hx : Layer P N ε M T τ X) (hε : 0 < ε) (hM : ε < M) (i : ↥D) :
    ∀ᵐ ω ∂μ, ∀ U ≤ T, (U : WithTop ℝ≥0) ≤ τ ω →
      Balance P α ε M (X ω) (N.N ω) U i := by
  obtain ⟨hp,hg,Z,hc,he,heq⟩ := hx.equation 0 T bot_le le_rfl i
  have hr := coordinate_integral hε hM i hx.paths hx.stop hp hg Z hc he
  filter_upwards [hx.paths,heq,hr] with ω hw hq hraw U hT hτ
  let V := velocity P (compensation α M) (X ω) (τ ω) i
  let W := fun v => (∫ z in Ioc ε M, z ∂marks α) * amp P i (X ω) v
  have hv : IntegrableOn V (Ioc 0 U) clock := (hq U ⟨bot_le,hT⟩).1
  have hj : IntegrableOn W (Ioc 0 U) clock :=
    ((amp_int hε hM i hp hw).mono_set (Ioc_subset_Ioc le_rfl hT)).const_mul _
  have hd : EqOn (speed P α ε M (X ω) i) (V - W) (Ioc 0 U) := by
    intro v hv
    simp only [speed,Pi.sub_apply,V,W,velocity,ite_eq_left ((WithTop.coe_le_coe.mpr hv.2).trans hτ)]
  refine ⟨(hv.sub hj).congr_fun hd.symm measurableSet_Ioc,?_⟩
  intro u hu
  have eq := (hq u ⟨bot_le,hu.trans hT⟩).2.symm.trans (hraw U hT hτ u hu)
  have sub := Ioc_subset_Ioc (le_refl (0 : ℝ≥0)) hu
  rw [setIntegral_congr_fun measurableSet_Ioc (hd.mono sub)]
  simp only [Pi.sub_apply]
  rw [integral_sub (hv.mono_set sub) (hj.mono_set sub)]
  unfold V W
  linarith


end Unified.Theory11
