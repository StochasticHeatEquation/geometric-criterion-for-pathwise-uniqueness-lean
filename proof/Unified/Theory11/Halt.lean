import Unified.TailJumpLocal
import Unified.Theory11.Return

noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {ε M : ℝ} {s t T : ℝ≥0}
    {ms : List (Mark D)} {S : Finset Point} {ν : Measure Point}

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X : Ω → Path D}
    {x : Path D} {a : Ω → State D} {A : State D × ℝ → State D}

variable {τ : Ω → WithTop ℝ≥0}

def cut (r : WithTop ℝ≥0) (u : ℝ≥0) : ℝ≥0 := r.recTopCoe u (fun v => min v u)

lemma cut_le (r : WithTop ℝ≥0) (u : ℝ≥0) : cut r u ≤ u := by
  cases r with
  | top => exact le_rfl
  | coe r => exact min_le_right r u

lemma le_cut_iff {r : WithTop ℝ≥0} {v u : ℝ≥0} :
    v ≤ cut r u ↔ (v : WithTop ℝ≥0) ≤ r ∧ v ≤ u := by
  cases r with
  | top => exact ⟨fun h => ⟨le_top,h⟩,fun h => h.2⟩
  | coe r => simp only [cut,WithTop.recTopCoe_coe,WithTop.coe_le_coe,le_min_iff]

lemma cut_eq {r : WithTop ℝ≥0} {u : ℝ≥0} (h : (u : WithTop ℝ≥0) ≤ r) : cut r u = u :=
  le_antisymm (cut_le _ _) (le_cut_iff.mpr ⟨h,le_rfl⟩)

def upper (r : WithTop ℝ≥0) (t : ℝ≥0) : ℕ → ℝ≥0
  | 0 => t
  | n+1 => let q := denseSeq ℝ≥0 n
           if q ≤ t ∧ r ≤ ↑q ∧ q ≤ upper r t n then q else upper r t n

lemma upper_lim (r : WithTop ℝ≥0) (t : ℝ≥0) :
    Tendsto (upper r t) atTop (𝓝[≥] (cut r t)) := by
  have hb (n) : cut r t ≤ upper r t n ∧ upper r t n ≤ t := by
    induction n with
    | zero => exact ⟨cut_le _ _,le_rfl⟩
    | succ n ih =>
      simp only [upper]
      split
      · next h => exact ⟨WithTop.coe_le_coe.mp
          ((le_cut_iff.mp (le_refl (cut r t))).1.trans h.2.1),h.1⟩
      · exact ih
  have hmono : Antitone (upper r t) := by
    apply antitone_nat_of_succ_le
    intro n
    simp only [upper]
    split
    · next h => exact h.2.2
    · exact le_rfl
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_,?_⟩,Eventually.of_forall
    fun n => (hb n).1⟩
  · intro u hu
    exact Eventually.of_forall fun n => hu.trans_le (hb n).1
  intro u hu
  by_cases h : t < u
  · exact Eventually.of_forall fun n => (hb n).2.trans_lt h
  obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hu)
  have ht := hn.2.le.trans (le_of_not_gt h)
  have hr : r ≤ ↑(denseSeq ℝ≥0 n) := le_of_not_gt
    (fun hh => hn.1.not_ge (le_cut_iff.mpr ⟨hh.le,ht⟩))
  filter_upwards [eventually_ge_atTop (n+1)] with k hk
  apply lt_of_le_of_lt (hmono hk)
  simp only [upper]
  split
  · exact hn.2
  · next h' => exact (lt_of_not_ge (fun hh => h' ⟨ht,hr,hh⟩)).trans hn.2

def haltPath (X : Ω → Path D) (τ : Ω → WithTop ℝ≥0) (ω : Ω) (v : ℝ≥0) :=
  X ω (cut (τ ω) v)

lemma halt_adapted (ha : Adapted F (fun u ω => X ω u)) (hc : ∀ ω, IsCadlag (X ω))
    (hτ : IsStoppingTime F τ) : Adapted F (fun u ω => haltPath X τ ω u) := by
  intro u
  have hh (v : ℝ≥0) (hv : v ≤ u) : Measurable[F u] (fun ω => X ω v) :=
    (ha v).mono (F.mono hv) le_rfl
  have hs (v : ℝ≥0) (hv : v ≤ u) : MeasurableSet[F u] {ω | τ ω ≤ ↑v} :=
    F.mono hv _ (hτ v)
  let : MeasurableSpace Ω := F u
  have hm (n : ℕ) : Measurable (fun ω => upper (τ ω) u n) ∧
      Measurable (fun ω => X ω (upper (τ ω) u n)) := by
    induction n with
    | zero => exact ⟨measurable_const,hh u le_rfl⟩
    | succ n ih =>
      by_cases h : denseSeq ℝ≥0 n ≤ u
      · have he := (hs _ h).inter (measurableSet_le (measurable_const
          (a := denseSeq ℝ≥0 n)) ih.1)
        simp only [upper,h,true_and,apply_ite (X _)]
        exact ⟨Measurable.ite he measurable_const ih.1,Measurable.ite he (hh _ h) ih.2⟩
      · simpa [upper,h] using ih
  apply measurable_of_tendsto_metrizable (fun n => (hm n).2)
  apply tendsto_pi_nhds.mpr
  intro ω
  exact (continuousWithinAt_Ioi_iff_Ici.mp ((hc ω).isRightContinuous _)).tendsto.comp
    (upper_lim (τ ω) u)

lemma halt_cadlag (hc : IsCadlag x) (r : WithTop ℝ≥0) :
    IsCadlag (fun t => x (cut r t)) := by
  cases r with
  | top => exact hc
  | coe r => exact Unified.Tail.cadlag_min hc r

omit m in
lemma halt_pre {ω : Ω} {v : ℝ≥0} (hc : IsCadlag (X ω)) (hv : 0 < v)
    (ht : (v : WithTop ℝ≥0) ≤ τ ω) :
    pre (haltPath X τ ω) v = pre (X ω) v := by
  have : NeBot (𝓝[<] v) := nhdsLT_neBot_of_exists_lt ⟨0,hv⟩
  apply leftLim_eq_of_tendsto
  apply (hc.tendsto_nhdsLT_leftLim v).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact congrArg (X ω) (cut_eq ((WithTop.coe_le_coe.mpr (show u < v from hu).le).trans ht)).symm

theorem halt_pred (h : Driven P N ε M T a X) (hτ : IsStoppingTime F τ) (s t : ℝ≥0) (i : ↥D) :
    MarkedPredictable F (field P s t ε M i (haltPath X τ)) := by
  exact adapted_pred (halt_adapted h.adapted h.paths hτ) (fun ω => halt_cadlag (h.paths ω) _) P ε M s t i


theorem halt_mem (h : Driven P N ε M T a X) (hτ : IsStoppingTime F τ)
    (hε : 0 < ε) (hM : ε < M) (ha : Integrable (fun ω => ‖a ω‖ ^ 2) μ)
    (s : ℝ≥0) (ht : t ≤ T) (i : ↥D) :
    MemLp (field P s t ε M i (haltPath X τ)) 2 (μ.prod (intensity α)) := by
  obtain ⟨G,hG,hp⟩ := driven_budget h hε hM ha
  apply budget_mem hε hM ht i (fun ω => halt_cadlag (h.paths ω) _)
    (halt_pred h hτ s t i).measurable hG
  filter_upwards [hp] with ω hw u hu using hw _ ((cut_le _ _).trans hu)

def allowed (r : WithTop ℝ≥0) := {v : ℝ≥0 | (v : WithTop ℝ≥0) ≤ r}

lemma allowed_meas (r : WithTop ℝ≥0) : MeasurableSet (allowed r) := by
  cases r with
  | top =>
    rw [show allowed ⊤ = univ from Set.eq_univ_of_forall (fun v => (show (v : WithTop ℝ≥0) ≤ ⊤ from le_top))]
    exact MeasurableSet.univ
  | coe r =>
    have he : allowed (↑r) = Iic r := Set.ext fun _ => WithTop.coe_le_coe
    rw [he]
    exact measurableSet_Iic

omit m in
lemma velocity_halt (P : Model D) (c : ℝ) (i : ↥D) (ω : Ω) (τ : Ω → WithTop ℝ≥0) :
    velocity P c (haltPath X τ ω) (τ ω) i =
      (allowed (τ ω)).indicator (fun v => drift P c (X ω v) i) := by
  funext v
  by_cases h : (v : WithTop ℝ≥0) ≤ τ ω
  · simp only [velocity,haltPath,ite_eq_left h,cut_eq h,
      indicator_of_mem (show v ∈ allowed (τ ω) from h)]
  · simp only [velocity,ite_eq_right h,indicator_of_notMem (show v ∉ allowed (τ ω) from h)]

omit m in
lemma velocity_read (P : Model D) (c : ℝ) (i : ↥D) (ω : Ω) (τ : Ω → WithTop ℝ≥0) (u : ℝ≥0) :
    (∫ v in Ioc 0 u, velocity P c (haltPath X τ ω) (τ ω) i v ∂clock) =
    ∫ v in Ioc 0 (cut (τ ω) u), drift P c (X ω v) i ∂clock := by
  have he : Ioc 0 u ∩ allowed (τ ω) = Ioc 0 (cut (τ ω) u) := by
    ext v
    simp only [mem_inter_iff,mem_Ioc,le_cut_iff,allowed,mem_ofPred_eq]
    tauto
  rw [velocity_halt,setIntegral_indicator (allowed_meas _),he]

lemma masked_kernel (h : Driven P N ε M T a X) (i : ↥D) (ω : Ω) (τ : Ω → WithTop ℝ≥0)
    (t u : ℝ≥0) :
    {q : Point | q.1 ≤ u}.indicator
        (fun q => stopped τ (field P 0 t ε M i (haltPath X τ)) (ω,q)) =
      kernel P ε M i (X ω) (cut (τ ω) (min u t)) := by
  funext q
  have hm : (ω,q) ∈ untilSet τ ↔ 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ τ ω := Iff.rfl
  have he : q.1 ∈ Ioc 0 (cut (τ ω) (min u t)) ↔
      0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ τ ω ∧ q.1 ≤ u ∧ q.1 ≤ t := by
    rw [mem_Ioc,le_cut_iff,le_min_iff]
  by_cases hi : (ω,q) ∈ untilSet τ
  · have hp := halt_pre (τ := τ) (h.paths ω) (hm.mp hi).1 (hm.mp hi).2
    have ha : q.1 ∈ Ioc 0 (cut (τ ω) (min u t)) ↔ q.1 ≤ u ∧ q.1 ∈ Ioc 0 t := by
      rw [he,mem_Ioc]
      exact ⟨fun h => ⟨h.2.2.1,h.1,h.2.2.2⟩,fun h => ⟨h.2.1,(hm.mp hi).2,h.1,h.2.2⟩⟩
    by_cases hu : q.1 ≤ u <;>
      simp only [stopped,indicator,hi,ite_true,field,kernel,noise,ha,mem_ofPred_eq,hu,hp,
        true_and,false_and,ite_false]
  · have hn : q.1 ∉ Ioc 0 (cut (τ ω) (min u t)) :=
      fun hq => hi (hm.mpr ⟨(he.mp hq).1,(he.mp hq).2.1⟩)
    simp only [stopped,indicator,hi,ite_false,ite_self,kernel,noise,hn,false_and]

lemma raw_read (h : Driven P N ε M T a X) (hε : 0 < ε) (hM : ε < M)
    (i : ↥D) (τ : Ω → WithTop ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, ∀ u : ℝ≥0,
      raw α (N.N ω) (fun q => stopped τ (field P 0 t ε M i (haltPath X τ)) (ω,q)) u =
        haltPath X τ ω (min u t) i - a ω i -
        ∫ v in Ioc 0 (min u t), velocity P (compensation α M) (haltPath X τ ω) (τ ω) i v ∂clock := by
  filter_upwards [driven_balance h hε hM i] with ω hw t ht u
  have hm : MeasurableSet {q : Point | q.1 ≤ u} := measurableSet_le measurable_fst measurable_const
  rw [raw,← integral_indicator hm,← integral_indicator hm,masked_kernel h,
    intensity_kernel,velocity_read]
  let r := cut (τ ω) (min u t)
  have hr : r ≤ T := (cut_le _ _).trans ((min_le_right _ _).trans ht)
  have hi := (drift_int P (compensation α M) T i (h.paths ω)).mono_set (Ioc_subset_Ioc le_rfl hr)
  have hj := ((amp_int hε hM i (driven_pred h 0 T i) (h.paths ω)).mono_set
    (Ioc_subset_Ioc le_rfl hr)).const_mul (∫ z in Ioc ε M, z ∂marks α)
  have he := hw.2 r hr
  rw [h.starts] at he
  unfold speed at he
  rw [integral_sub hi hj] at he
  unfold haltPath
  dsimp only [r] at he
  linarith

def total (P : Model D) (N : MarkedPRM α μ F) (ε M : ℝ) (X : Ω → Path D)
    (τ : Ω → WithTop ℝ≥0) (i : ↥D) (t u : ℝ≥0) (ω : Ω) :=
  raw α (N.N ω) (fun q => stopped τ (field P 0 t ε M i (haltPath X τ)) (ω,q)) u

lemma total_version (h : Driven P N ε M T a X) (hτ : IsStoppingTime F τ)
    (hε : 0 < ε) (hM : ε < M) (ha : Integrable (fun ω => ‖a ω‖ ^ 2) μ)
    (ht : t ≤ T) (i : ↥D) :
    (∀ᵐ ω ∂μ, IsCadlag (fun u => total P N ε M X τ i t u ω)) ∧
    (∀ u, total P N ε M X τ i t u =ᵐ[μ]
      N.process ((halt_pred h hτ 0 t i).stopped hτ)
        (stopped_memLp hτ (halt_mem h hτ hε hM ha 0 ht i)) u) := by
  let A := cellWindow P α t M i hε
  have hp := (halt_pred h hτ 0 t i).stopped hτ
  have hc : ∀ᵐ ω ∂μ, IsCadlag (haltPath X τ ω) :=
    ae_of_all _ fun ω => halt_cadlag (h.paths ω) _
  obtain ⟨hs,hb,h0⟩ := cell_domination P α t τ hε hM i hc
  constructor
  · filter_upwards [hb,MarkedPRM.CountProof.N_fin N A] with ω hw hn
    exact raw_cadlag_of_integrable (section_int A hp hs ω hw hn)
      (section_int A hp hs ω hw A.finite)
  · exact fun u => (process_sections_ae N A hp hb hs h0 _ u).symm

theorem driven_layer (h : Driven P N ε M T a X) (hτ : IsStoppingTime F τ)
    (hε : 0 < ε) (hM : ε < M) (ha : Integrable (fun ω => ‖a ω‖ ^ 2) μ) :
    Layer P N ε M T τ (haltPath X τ) := by
  refine ⟨hτ,ae_of_all _ (fun ω => halt_cadlag (h.paths ω) _),?_⟩
  intro s t hst ht i
  have hs := hst.trans ht
  have ht' := total_version h hτ hε hM ha ht i
  have hs' := total_version h hτ hε hM ha hs i
  refine ⟨halt_pred h hτ s t i,halt_mem h hτ hε hM ha s ht i,
    fun u => total P N ε M X τ i t u - total P N ε M X τ i s u,?_,?_,?_⟩
  · filter_upwards [ht'.1,hs'.1] with ω h1 h2 using h1.sub h2
  · intro u
    refine ((ht'.2 u).sub (hs'.2 u)).trans (process_diff _ _ _ _ _ _ ?_ u)
    funext p
    by_cases hp : p ∈ untilSet τ
    · have hz : 0 < p.2.1 := hp.1
      rcases lt_or_ge s p.2.1 with hq|hq
      · simp [stopped,hp,field,noise,hz,hq,hq.not_ge]
      · simp [stopped,hp,field,noise,hz,hq,hq.not_gt,hq.trans hst]
    · simp [stopped,hp]
  · filter_upwards [raw_read h hε hM i τ] with ω hw
    intro u hu
    let V := velocity P (compensation α M) (haltPath X τ ω) (τ ω) i
    have hi : IntegrableOn V (Ioc 0 T) clock := by
      unfold V
      rw [velocity_halt]
      exact (drift_int P _ T i (h.paths ω)).indicator (allowed_meas _)
    refine ⟨hi.mono_set (Ioc_subset_Ioc bot_le (hu.2.trans ht)),?_⟩
    simp only [Pi.sub_apply,total,hw t ht u,hw s hs u,min_eq_left hu.2,min_eq_right hu.1]
    have hd := integral_diff hi hu.1 (hu.2.trans ht)
    unfold V at hd
    linarith


end Unified.Theory11
