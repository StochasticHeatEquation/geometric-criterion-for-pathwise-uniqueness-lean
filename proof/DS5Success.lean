import Unified.DotTakeover.HalfContinuous
import Unified.Theory07.ConditionalLoss

/-! Conditional reduction for success-transfer-proof at 710c9d1.
    The size-biased ordered-growth input is stated separately.
    No independence of the killed process and the ordered pair is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal
namespace DS5.Success
open Unified.Theory07.Killing
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] {M Y : ℝ≥0 → Ω → ℝ}
  {u r : ℝ≥0}

def RC (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) :=
  ∀ᵐ ω ∂P, ∀ t < u, ContinuousWithinAt (fun v => X v ω) (Ici t) t

/-- Time endpoints are included, even on a path with a jump at the right endpoint. -/
def tube (Y M : ℝ≥0 → Ω → ℝ) (f : ℝ≥0 → ℝ) (R : ℝ) (u : ℝ≥0) : Set Ω :=
  {ω | ∀ t ≤ u, f t ≤ Y t ω ∧ M t ω ≤ R}

theorem complete_event {S D : Set Ω} (hD : MeasurableSet[F u] D)
    (e : S =ᵐ[P] D) : MeasurableSet[F u] S := by
  rw [← symmDiff_symmDiff_cancel_left D S]
  exact hD.symmDiff (Filtration.IsComplete.measurableSet_of_null
    (measure_symmDiff_eq_zero_iff.mpr e.symm) u)

/-- Strict failure is detectable on a countable dense set plus the endpoint. -/
theorem hit_meas (A B : ℝ≥0 → Ω → ℝ)
    (ma : ∀ t ≤ u, Measurable[F u] (A t))
    (mb : ∀ t ≤ u, Measurable[F u] (B t))
    (ra : RC P A u) (rb : RC P B u) :
    MeasurableSet[F u] {ω | ∃ t ≤ u, A t ω < B t ω} := by
  let E (t : ℝ≥0) := {ω | A t ω < B t ω}
  let d := denseSeq ℝ≥0
  have em (t : ℝ≥0) (ht : t ≤ u) : MeasurableSet[F u] (E t) :=
    measurableSet_lt (ma t ht) (mb t ht)
  refine complete_event (P := P) (F := F) (u := u)
    (D := E u ∪ ⋃ n : ℕ, E (min (d n) u))
    ((em u le_rfl).union (MeasurableSet.iUnion fun n => em _ (min_le_right _ _))) ?_
  filter_upwards [ra,rb] with ω ha hb
  constructor
  · rintro ⟨t,ht,h⟩
    rcases ht.eq_or_lt with he | hl
    · subst t
      exact Or.inl h
    have he : {v | A v ω < B v ω} ∈ 𝓝[>] t :=
      ((ha t hl).mono Ioi_subset_Ici_self).tendsto.eventually_lt
        ((hb t hl).mono Ioi_subset_Ici_self).tendsto h
    obtain ⟨b,hb',hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hl).mp he
    obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
      (Set.nonempty_Ioo.mpr (lt_min (show t < b from hb') hl))
    have hn' : d n < b ∧ d n < u := lt_min_iff.mp hn.2
    refine Or.inr (mem_iUnion.mpr ⟨n,?_⟩)
    rw [min_eq_left hn'.2.le]
    exact hsub ⟨hn.1,hn'.1⟩
  · rintro (hu | hd)
    · exact ⟨u,le_rfl,hu⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hd
    exact ⟨min (d n) u,min_le_right _ _,hn⟩

theorem tube_meas (hM : Martingale M F P) (hY : Supermartingale Y F P)
    (rm : RC P M u) (ry : RC P Y u)
    {f : ℝ≥0 → ℝ} (hf : Continuous f) (R : ℝ) :
    MeasurableSet[F u] (tube Y M f R u) := by
  have e : tube Y M f R u =
      ({ω | ∃ t ≤ u, Y t ω < f t} ∪ {ω | ∃ t ≤ u, R < M t ω})ᶜ := by
    ext ω
    simp only [tube,mem_setOf_eq,mem_compl_iff,mem_union,not_or,not_exists,not_and,not_lt]
    constructor
    · exact fun h => ⟨fun t ht => (h t ht).1,fun t ht => (h t ht).2⟩
    · exact fun h t ht => ⟨h.1 t ht,h.2 t ht⟩
  rw [e]
  refine MeasurableSet.compl (MeasurableSet.union ?_ ?_)
  · exact hit_meas (P:=P) (F:=F) (u:=u) Y (fun t _ => f t)
      (fun t ht => (hY.stronglyAdapted t).measurable.mono (F.mono ht) le_rfl)
      (fun _ _ => measurable_const) ry
      (ae_of_all _ fun _ _ _ => hf.continuousWithinAt)
  · exact hit_meas (P:=P) (F:=F) (u:=u) (fun _ _ => R) M
      (fun _ _ => measurable_const)
      (fun t ht => (hM.stronglyAdapted t).measurable.mono (F.mono ht) le_rfl)
      (ae_of_all _ fun _ _ _ => continuousWithinAt_const) rm

/-- The endpoint density can be stopped at u on a genuine F_u event. -/
theorem stop_weight (hM : Martingale M F P) (hu : u ≤ 2)
    {D : Set Ω} (hd : MeasurableSet[F u] D) :
    P[D.indicator (M 2) | F 0] =ᵐ[P] P[D.indicator (M u) | F 0] := by
  refine (condExp_condExp_of_le (F.mono (show 0 ≤ u from bot_le)) (F.le u)).symm.trans
    (condExp_congr_ae ?_)
  refine (condExp_indicator (hM.integrable 2) hd).trans ?_
  filter_upwards [hM.condExp_ae_eq hu] with ω hw
  by_cases ho : ω ∈ D <;> simp [ho,hw]

/-- Model-free part. g is the unrestricted mass floor. S tests the killed floor g/2
    and the unrestricted upper barrier throughout [0,u]. -/
theorem transfer (hM : Martingale M F P) (hY : Supermartingale Y F P)
    (hu : u ≤ r) (hr : r ≤ 2)
    (rm : RC P M r) (ry : RC P Y u)
    (nn : 0 ≤ᵐ[P] M 2) (nm : 0 ≤ᵐ[P] M u) (dom : Y u ≤ᵐ[P] M u)
    {g : ℝ≥0 → ℝ} (hg : Continuous g) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hfloor : δ ≤ g u / 2)
    (growth : ∀ᵐ ω ∂P, 3 * M 0 ω / 4 ≤
      P[(tube M M g R r).indicator (M 2) | F 0] ω)
    (loss : ∀ᵐ ω ∂P, P[M u - Y u | F 0] ω ≤ M 0 ω / 8) :
    let S := tube Y M (fun v => g v / 2) R u
    MeasurableSet[F u] S ∧ ∀ᵐ ω ∂P,
      M 0 ω / 2 / R ≤ P[S.indicator (fun _ => (1:ℝ)) | F 0] ω ∧
      P[S.indicator (fun _ => (1:ℝ)) | F 0] ω ≤ M 0 ω / δ := by
  classical
  let S := tube Y M (fun v => g v / 2) R u
  let G := tube M M g R r
  let B := {ω | ∃ t ≤ u, Y t ω < M t ω / 2}
  let I := S.indicator (fun _ => (1:ℝ))
  have rm' : RC P M u := rm.mono fun ω hω t ht => hω t (ht.trans_le hu)
  have hs : MeasurableSet[F u] S := tube_meas hM hY rm' ry (hg.div_const 2) R
  have hb : MeasurableSet[F u] B := hit_meas (P:=P) (F:=F) (u:=u) Y
    (fun t ω => M t ω / 2)
    (fun t ht => (hY.stronglyAdapted t).measurable.mono (F.mono ht) le_rfl)
    (fun t ht => ((hM.stronglyAdapted t).measurable.div_const 2).mono (F.mono ht) le_rfl)
    ry (rm'.mono fun ω hω t ht => (hω t ht).div_const 2)
  have hG : MeasurableSet[F r] G := tube_meas hM hM.supermartingale rm rm hg R
  have iS := (hM.integrable 2).indicator (F.le u _ hs)
  have iB := (hM.integrable 2).indicator (F.le u _ hb)
  have iG := (hM.integrable 2).indicator (F.le r _ hG)
  have iI : Integrable I P := (integrable_const _).indicator (F.le u _ hs)
  have incl : G.indicator (M 2) ≤ᵐ[P] S.indicator (M 2) + B.indicator (M 2) := by
    filter_upwards [nn] with ω hn
    change 0 ≤ M 2 ω at hn
    have cov (h : ω ∈ G) (h' : ω ∉ B) : ω ∈ S := by
      intro t ht
      have h1 := h t (ht.trans hu)
      have h2 : M t ω / 2 ≤ Y t ω := le_of_not_gt fun he => h' ⟨t,ht,he⟩
      exact ⟨(div_le_div_of_nonneg_right h1.1 (by norm_num : (0:ℝ) ≤ 2)).trans h2,h1.2⟩
    by_cases x : ω ∈ G <;> by_cases y : ω ∈ B <;> by_cases z : ω ∈ S <;>
      simp [x,y,z,hn] <;> first | linarith | exact (z (cov x y)).elim
  have lo : S.indicator (M u) ≤ᵐ[P] R • I := by
    filter_upwards with ω
    by_cases h : ω ∈ S
    · simpa [I,h] using (h u le_rfl).2
    · simp [I,h]
  have up : δ • I ≤ᵐ[P] M u := by
    filter_upwards [nm,dom] with ω hn hd
    by_cases h : ω ∈ S
    · simpa [I,h] using hfloor.trans ((h u le_rfl).1.trans hd)
    · simpa [I,h] using (show 0 ≤ M u ω from hn)
  have half := Group01Cross.conditional_half_loss_ae hM hY u dom rm' ry
  refine ⟨hs,?_⟩
  filter_upwards [growth,loss,half,condExp_mono (m:=F 0) iG (iS.add iB) incl,
    condExp_add iS iB (F 0),stop_weight hM (hu.trans hr) hs,stop_weight hM (hu.trans hr) hb,
    condExp_mono (m:=F 0) ((hM.integrable u).indicator (F.le u _ hs)) (iI.smul R) lo,
    condExp_mono (m:=F 0) (iI.smul δ) (hM.integrable u) up,
    condExp_smul (μ:=P) R I (F 0),condExp_smul (μ:=P) δ I (F 0),
    hM.condExp_ae_eq (show 0 ≤ u from bot_le)] with ω hg' hl hf hi ha hS hB hLo hUp hRc hδc hm
  change 3 * M 0 ω / 4 ≤ P[G.indicator (M 2) | F 0] ω at hg'
  change P[B.indicator (M u) | F 0] ω ≤ 2 * P[M u - Y u | F 0] ω at hf
  rw [ha,Pi.add_apply,hS,hB] at hi
  rw [hRc,Pi.smul_apply,smul_eq_mul] at hLo
  rw [hm,hδc,Pi.smul_apply,smul_eq_mul] at hUp
  change M 0 ω / 2 / R ≤ P[I | F 0] ω ∧ P[I | F 0] ω ≤ M 0 ω / δ
  exact ⟨(div_le_iff₀ hR).mpr (by linarith only [hg',hl,hf,hi,hLo]),
    (le_div_iff₀ hδ).mpr (by rwa [mul_comm])⟩

variable {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {W : ℝ≥0 → Ξ → ℝ} {J : ℕ} {q K C H R : ℝ}

/-- The starting law may depend on the past. No positive mass is inferred off A. -/
def Start (P : Measure Ω) (F : Filtration ℝ≥0 m) (M Y : ℝ≥0 → Ω → ℝ)
    (A : Set Ω) (law : Ω → Measure ℝ) (W : ℝ≥0 → Ξ → ℝ) (Q : Measure Ξ)
    (J : ℕ) (u : ℝ≥0) (K q C : ℝ) : Prop :=
  ∀ᵐ ω ∂P, (ω ∉ A → M 0 ω = 0) ∧ (ω ∈ A →
    0 ≤ M 0 ω ∧ IsProbabilityMeasure (law ω) ∧ Integrable (fun x => x^4) (law ω) ∧
    (∫ x, x^4 ∂law ω) ≤ C * s J ^ 2 ∧
    P[Y u | F 0] ω = M 0 ω * ∫ x, survival W Q J u K q x ∂law ω)

theorem eighth (hW : IsBrownianReal W Q) (hq : 2 < q) (hK : 0 < K)
    (hc : lossBound J K q C ≤ 1/8)
    (hM : Martingale M F P) (hY : Supermartingale Y F P)
    (hy : 0 ≤ᵐ[P] Y u) {A : Set Ω} {law : Ω → Measure ℝ}
    (hs : Start P F M Y A law W Q J u K q C) :
    ∀ᵐ ω ∂P, P[M u - Y u | F 0] ω ≤ M 0 ω / 8 := by
  filter_upwards [hs,condExp_sub (hM.integrable u) (hY.integrable u) (F 0),
    hM.condExp_ae_eq (show 0 ≤ u from bot_le),condExp_nonneg (m:=F 0) hy]
    with ω hw he hm hp
  rw [he,Pi.sub_apply,hm]
  by_cases ha : ω ∈ A
  · obtain ⟨h0,hprob,hi,h4,heq⟩ := hw.2 ha
    letI : IsProbabilityMeasure (law ω) := hprob
    rw [heq]
    exact (deficit_bound hW hi h4 hK hq u h0).trans
      (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hc h0)
  · rw [hw.1 ha,zero_div]
    exact sub_le_self 0 hp

def floorAt (J : ℕ) (H R : ℝ) (t : ℝ≥0) := R⁻¹ * (s J + (t:ℝ)) ^ H
def terminalFloor (H R : ℝ) := R⁻¹ * ((1:ℝ)/2) ^ H / 2
def last (J : ℕ) := (1 - s J).toNNReal

theorem floor_cont (J : ℕ) (H R : ℝ) : Continuous (floorAt J H R) := by
  unfold floorAt
  exact continuous_const.mul ((continuous_const.add NNReal.continuous_coe).rpow_const
    (fun x => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg (s_pos J) x.coe_nonneg))))

theorem terminal_pos (H : ℝ) (hR : 0 < R) : 0 < terminalFloor H R :=
  div_pos (mul_pos (inv_pos.mpr hR) (Real.rpow_pos_of_pos (by norm_num) H)) (by norm_num)

/-- Take epsilon = 1/4 in conditional ordered growth. The same K threshold works
    for every realization of the start, every J with h ≤ 1/4, and every u. -/
theorem success_uniform (hW : IsBrownianReal W Q) (hq : 2 < q) (hc : 0 ≤ C)
    (hH : 0 ≤ H) (hR : 0 < R) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ J : ℕ, s J ≤ 1/4 →
      ∀ u : ℝ≥0, (1:ℝ)/2 ≤ u → (u:ℝ) ≤ 3/4 →
      ∀ (A : Set Ω) (law : Ω → Measure ℝ) (M Y : ℝ≥0 → Ω → ℝ),
      Martingale M F P → Supermartingale Y F P →
      RC P M (last J) → RC P Y u → 0 ≤ᵐ[P] M 2 → 0 ≤ᵐ[P] Y u → Y u ≤ᵐ[P] M u →
      Start P F M Y A law W Q J u K q C →
      (∀ᵐ ω ∂P, 3 * M 0 ω / 4 ≤
        P[(tube M M (floorAt J H R) R (last J)).indicator (M 2) | F 0] ω) →
      let S := tube Y M (fun v => floorAt J H R v / 2) R u
      MeasurableSet[F u] S ∧ ∀ᵐ ω ∂P,
        M 0 ω / 2 / R ≤ P[S.indicator (fun _ => (1:ℝ)) | F 0] ω ∧
        P[S.indicator (fun _ => (1:ℝ)) | F 0] ω ≤ M 0 ω / terminalFloor H R := by
  obtain ⟨K₀,h1,h0⟩ := uniform_threshold hq hc (by norm_num : (0:ℝ) < 1/8)
  refine ⟨K₀,h1,?_⟩
  intro K hK J hJ u hu hl A law M Y hM hY rm ry nn ny dom hs growth
  have hx : ((last J):ℝ) = 1 - s J := Real.coe_toNNReal _ (by linarith)
  have hur : u ≤ last J := NNReal.coe_le_coe.mp (by linarith)
  have hr : last J ≤ 2 := by
    apply NNReal.coe_le_coe.mp
    push_cast
    linarith [s_pos J]
  have hδ : terminalFloor H R ≤ floorAt J H R u / 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/2)
        (show (1:ℝ)/2 ≤ s J + (u:ℝ) by linarith [s_pos J]) hH) (inv_nonneg.mpr hR.le))
          (by norm_num : (0:ℝ) ≤ 2)
  exact transfer hM hY hur hr rm ry nn (ny.trans dom) dom (floor_cont J H R)
    hR (terminal_pos H hR) hδ growth
    (eighth hW hq (by linarith : 0 < K) (h0 K hK J).le hM hY ny hs)

#print axioms complete_event
#print axioms hit_meas
#print axioms tube_meas
#print axioms stop_weight
#print axioms transfer
#print axioms eighth
#print axioms floor_cont
#print axioms terminal_pos
#print axioms success_uniform
end DS5.Success
