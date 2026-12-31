import Unified.Theory11.Words

noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {ε M : ℝ} {s t T : ℝ≥0}
    {ms : List (Mark D)} {S : Finset Point} {ν : Measure Point}

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X : Ω → Path D}
    {x : Path D} {a : Ω → State D} {A : State D × ℝ → State D}

lemma read_cont (P : Model D) (hA : Continuous A) (u s : ℝ) (l : List (Mark D)) :
    Continuous (fun b => readPath P A u l s b) := by
  induction l generalizing s with
  | nil =>
    simp only [readPath]
    exact hA.comp (continuous_id.prodMk continuous_const)
  | cons v l ih =>
    simp only [readPath]
    split
    · exact hA.comp (continuous_id.prodMk continuous_const)
    · apply (ih v.time).comp
      apply continuous_pi
      intro i
      obtain ⟨K,hK⟩ := P.lip
      have hb := hK.continuous
      unfold jump
      by_cases h : i = v.site <;> simp only [h,ite_true,ite_false] <;> fun_prop

lemma read_cadlag (P : Model D) (hA : Continuous A) (l : List (Mark D)) (s : ℝ) (b : State D) :
    IsCadlag (fun u : ℝ≥0 => readPath P A u l s b) := by
  induction l generalizing s b with
  | nil =>
    simp only [readPath]
    exact (hA.comp (continuous_const.prodMk (NNReal.continuous_coe.sub continuous_const))).isCadlag
  | cons v l ih =>
    let f := fun u : ℝ≥0 => A (b,(u:ℝ)-s)
    let g := fun u : ℝ≥0 => readPath P A u l v.time (jump P v (A (b,v.time-s)))
    have hf : Continuous f := by unfold f; fun_prop
    have hg : IsCadlag g := ih _ _
    simp only [readPath]
    constructor
    · intro u
      by_cases h : (u:ℝ) < v.time
      · rw [ContinuousWithinAt,ite_eq_left h]
        apply (hf.continuousWithinAt (x := u) (s := Ioi u)).tendsto.congr'
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          (NNReal.continuous_coe.continuousAt (gt_mem_nhds h))] with w hw
        exact (ite_eq_left (show (w:ℝ) < v.time from hw)).symm
      · rw [ContinuousWithinAt,ite_eq_right h]
        apply (hg.isRightContinuous u).tendsto.congr'
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact (ite_eq_right (not_lt.mpr ((not_lt.mp h).trans
          (show (u:ℝ) ≤ w from (show u < w from hw).le)))).symm
    · intro u
      by_cases h : (u:ℝ) ≤ v.time
      · refine ⟨f u,(hf.continuousWithinAt (x := u) (s := Iio u)).tendsto.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact (ite_eq_left ((show (w:ℝ) < u from hw).trans_le h)).symm
      · obtain ⟨z,hz⟩ := hg.tendsto_nhdsLT u
        refine ⟨z,hz.congr' ?_⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          (NNReal.continuous_coe.continuousAt (lt_mem_nhds (not_le.mp h)))] with w hw
        exact (ite_eq_right (show v.time < (w:ℝ) from hw).not_gt).symm

def run (P : Model D) (A : State D × ℝ → State D) (L : Ω → List (Mark D))
    (a : Ω → State D) (ω : Ω) (u : ℝ≥0) := readPath P A u (L ω) 0 (a ω)

theorem run_adapted (H : Tape P N ε M T) (hA : Continuous A) (ha : Measurable[F 0] a) :
    Adapted F (fun u ω => run P A H.L a ω u) := by
  intro u
  have hm := measurable_uncurry_of_continuous_of_measurable
    (u := fun b l => readPath P A u l 0 b) (read_cont P hA _ _) (read_word P hA u)
  have hi : Measurable[F u] a := ha.mono (F.mono bot_le) le_rfl
  by_cases hu : u ≤ T
  · have he : (fun ω => run P A H.L a ω u) =
        fun ω => readPath P A u (before u (H.L ω)) 0 (a ω) :=
      funext fun ω => (causal P A u (H.L ω) _ _).symm
    dsimp only
    rw [he]
    exact hm.comp (hi.prodMk (H.past u hu))
  · exact hm.comp (hi.prodMk (H.full.mono (F.mono (le_of_not_ge hu)) le_rfl))

structure Driven (P : Model D) (N : MarkedPRM α μ F) (ε M : ℝ) (T : ℝ≥0)
    (a : Ω → State D) (X : Ω → Path D) : Prop where
  adapted : Adapted F (fun u ω => X ω u)
  paths : ∀ ω, IsCadlag (X ω)
  starts : ∀ ω, X ω 0 = a ω
  follows : ∀ᵐ ω ∂μ, ∃ S l, Sample P T ε M (N.N ω) S ∧ Recorded P ε M T 0 S l ∧
    Follows P (compensation α ε) T (realPath X ω) l 0 (a ω)

lemma follows_start (h : Recorded P ε M T s S ms) {c : ℝ} {b : State D} {f : ℝ → State D}
    (hf : Follows P c T f ms s b) : f s = b := by
  cases h with
  | nil => exact hf.2.1
  | cons hq hb hz hs ht tail =>
    rw [Follows] at hf
    obtain ⟨_,_,he,_,he',_⟩ := hf
    exact (he' _ ⟨le_rfl,hs⟩).trans he

theorem driven_exists [F.IsComplete μ] (N : MarkedPRM α μ F) (P : Model D)
    (T : ℝ≥0) (M : ℝ) (hε : 0 < ε) (ha : Measurable[F 0] a) :
    ∃ X, Driven P N ε M T a X := by
  obtain ⟨H⟩ := tape_exists N P T M hε
  obtain ⟨A,hA,hArc⟩ := continuous_arc P (compensation α ε) T T.val_nonneg
  let X := run P A H.L a
  have hr (ω) : Follows P (compensation α ε) T (realPath X ω) (H.L ω) 0 (a ω) := by
    obtain ⟨S,hS⟩ := H.valid ω
    have ht : Ordered T (H.L ω) 0 := (recorded_strict hS).2.2
    obtain ⟨f,hf⟩ := follows_exists P (compensation α ε) (a ω) ht
    apply follows_eqOn hf ht
    intro u hu
    simp only [realPath,X,run,Real.coe_toNNReal _ hu.1]
    exact readPath_eq (compensation_nonneg α hε) hArc ht hf (by simp) u hu
  refine ⟨X,run_adapted H hA ha,fun ω => read_cadlag P hA _ _ _,?_,?_⟩
  · intro ω
    obtain ⟨S,hS⟩ := H.valid ω
    simpa [realPath] using follows_start hS (hr ω)
  · filter_upwards [H.good] with ω hw
    obtain ⟨S,hs,hg⟩ := hw
    exact ⟨S,H.L ω,hs,hg,hr ω⟩


def earlier (u : ℝ≥0) : ℕ → ℝ≥0
  | 0 => 0
  | n+1 => let q := denseSeq ℝ≥0 n
           if q < u ∧ earlier u n ≤ q then q else earlier u n

lemma earlier_lim {u : ℝ≥0} (hu : 0 < u) : Tendsto (earlier u) atTop (𝓝[<] u) := by
  have hlt (n) : earlier u n < u := by
    induction n with
    | zero => exact hu
    | succ n ih =>
      simp only [earlier]
      split
      · next h => exact h.1
      · exact ih
  have hmono : Monotone (earlier u) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [earlier]
    dsimp only
    split
    · next h => exact h.2
    · exact le_rfl
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_,?_⟩,Eventually.of_forall hlt⟩
  · intro r hr
    obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hr)
    filter_upwards [eventually_ge_atTop (n+1)] with k hk
    apply lt_of_lt_of_le _ (hmono hk)
    rw [earlier]
    dsimp only
    split
    · exact hn.1
    · next h => exact hn.1.trans (lt_of_not_ge (fun h' => h ⟨hn.2,h'⟩))
  · intro r hr
    exact Eventually.of_forall fun n => (hlt n).trans hr

lemma pred_time (F : Filtration ℝ≥0 m) :
    Measurable[F.predictable] (fun p : ℝ≥0 × Ω => p.1) := by
  apply measurable_of_Ioi
  intro u
  convert measurableSet_predictable_Ioi_prod (𝓕 := F) (i := u) MeasurableSet.univ using 1
  ext p
  simp

lemma earlier_predictable (ha : Adapted F (fun u ω => X ω u)) (n : ℕ) :
    Measurable[F.predictable] (fun p : ℝ≥0 × Ω => earlier p.1 n) ∧
    Measurable[F.predictable] (fun p : ℝ≥0 × Ω => X p.2 (earlier p.1 n)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  induction n with
  | zero =>
    refine ⟨measurable_const,?_⟩
    intro B hB
    have h := ha 0 hB
    convert (measurableSet_predictable_singleton_bot_prod (𝓕 := F) h).union
      (measurableSet_predictable_Ioi_prod (𝓕 := F) (i := 0) h) using 1
    ext p
    change X p.2 0 ∈ B ↔ (p.1 = 0 ∧ X p.2 0 ∈ B) ∨ (0 < p.1 ∧ X p.2 0 ∈ B)
    rcases eq_or_ne p.1 0 with he|he
    · simp [he]
    · simp [he,show 0 < p.1 from pos_of_ne_zero he]
  | succ n ih =>
    let q := denseSeq ℝ≥0 n
    let E := {p : ℝ≥0 × Ω | q < p.1 ∧ earlier p.1 n ≤ q}
    have hm : MeasurableSet E :=
      (measurableSet_lt measurable_const (pred_time F)).inter
        (measurableSet_le ih.1 measurable_const)
    refine ⟨?_,?_⟩
    · simp only [earlier]
      exact Measurable.ite hm measurable_const ih.1
    intro B hB
    have h := measurableSet_predictable_Ioi_prod (𝓕 := F) (i := q) (ha q hB)
    convert (hm.inter h).union (hm.compl.inter (ih.2 hB)) using 1
    ext p
    change X p.2 (earlier p.1 (n+1)) ∈ B ↔
      (p ∈ E ∧ q < p.1 ∧ X p.2 q ∈ B) ∨ (p ∉ E ∧ X p.2 (earlier p.1 n) ∈ B)
    by_cases he : p ∈ E
    · simp only [earlier,ite_eq_left (show denseSeq ℝ≥0 n < p.1 ∧ earlier p.1 n ≤ denseSeq ℝ≥0 n from he)]
      simp [he,he.1]
      rfl
    · have ht : ¬ (denseSeq ℝ≥0 n < p.1 ∧ earlier p.1 n ≤ denseSeq ℝ≥0 n) := he
      simp [earlier,ht,he]

lemma pre_predictable (ha : Adapted F (fun u ω => X ω u)) (hc : ∀ ω, IsCadlag (X ω)) :
    Measurable[F.predictable] (fun p : ℝ≥0 × Ω => pre (X p.2) p.1) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  refine measurable_of_tendsto_metrizable (fun n => (earlier_predictable ha n).2)
    (tendsto_pi_nhds.mpr ?_)
  rintro ⟨u,ω⟩
  by_cases h : 0 < u
  · exact ((hc ω).tendsto_nhdsLT_leftLim u).comp (earlier_lim h)
  have he : u = 0 := le_antisymm (le_of_not_gt h) bot_le
  subst u
  have hz (n) : earlier 0 n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [earlier,ih]
  simpa only [pre,leftLim_eq_of_isBot (show IsBot (0:ℝ≥0) from fun _ => bot_le),hz] using
    (tendsto_const_nhds (x := X ω 0) (f := atTop (α := ℕ)))

theorem adapted_pred (ha : Adapted F (fun u ω => X ω u)) (hc : ∀ ω, IsCadlag (X ω))
    (P : Model D) (ε M : ℝ) (s t : ℝ≥0) (i : ↥D) :
    MarkedPredictable F (field P s t ε M i X) := by
  obtain ⟨K,hK⟩ := P.lip
  have hb := hK.continuous.measurable
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm := pred_time F
  have hp := pre_predictable ha hc
  unfold MarkedPredictable field noise
  apply Measurable.ite
  · exact ((hm.comp measurable_fst) measurableSet_Ioc).inter
      ((measurable_snd.fst measurableSet_Ico).inter (measurable_snd.snd measurableSet_Ioc))
  · exact ((measurable_const.mul (hb.comp ((measurable_pi_apply i).comp
      (hp.comp measurable_fst)))).mul measurable_snd.snd).div_const _
  · exact measurable_const


theorem driven_pred (h : Driven P N ε M T a X) (s t : ℝ≥0) (i : ↥D) :
    MarkedPredictable F (field P s t ε M i X) := by
  exact adapted_pred h.adapted h.paths P ε M s t i

end Unified.Theory11
