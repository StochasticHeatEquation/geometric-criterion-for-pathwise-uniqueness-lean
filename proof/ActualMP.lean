import MidpointMP
import BlockIndep
import Actual.ObservedFactor
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology
open SHEClosed.Actual SHEClosed.Actual.Takeover SHEClosed.Actual.Takeover.Halfline SHEClosed.Actual.Takeover.Unsmoothed
open SHEClosed.Actual.Limit SHEClosed.Actual.Driven SHEClosed.Actual.Slice
open Group15V2.Halfline SheTheorem Unified.Stable SHEClosed.Actual.PathSpace
open SHEClosed.Actual.Tight CriticalGeometry ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline.Marginal.MP
attribute [local instance] measure_borel measure_countable
section Aux
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {δ : Index} {n : ℕ} (D : MarkedPRM δ P F)
    (L : Layer δ n) (σ : FiniteMeasure ℝ) {a γ : ℝ} (b : Scheme a)
    (hn : 0 < n) (hg : γ ∈ Icc (0:ℝ) 1) {t : ℝ≥0}

def terminalAt (t : ℝ≥0) (ν : Arr) := densityFinite fun x =>
  (Driven.field (recipe L b hn hg) σ 0 (Law.record n t ν) t x).toNNReal

theorem terminal_meas (t : ℝ≥0) : Measurable (terminalAt L σ b hn hg t) := by
  apply density_meas
  exact measurable_real_toNNReal.comp ((field_meas _ _ _).comp
    (f:=fun z : Arr × ℝ => (Law.record n t z.1,(t:ℝ),z.2))
    (((Law.record_meas n t).comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd)))

theorem terminal_law [F.IsComplete P] (ht : 0 < t) :
    (P.map (Driven.observed D L)).map (fun a => (terminalAt L σ b hn hg t a,a)) =
    P.map (fun ω => (rawPath D L σ b hn hg t ω,Driven.observed D L ω)) := by
  have mm : Measurable (fun a => (terminalAt L σ b hn hg t a,a)) :=
    (terminal_meas L σ b hn hg t).prodMk measurable_id
  rw [Measure.map_map mm (obs_meas D L)]
  apply Measure.map_congr
  filter_upwards [(boxes D L).1, Law.absent D L t, raw_trace D L σ b hn hg] with ω hv ha h
  have eq := (h t ht).1
  rw [Law.no_jump_mass ha,add_zero] at eq
  have hf : IsFiniteMeasure (Paths.densityMeasure (rawStage D L σ b hn hg t ω)) := by
    rw [← eq]
    infer_instance
  refine Prod.ext ?_ rfl
  change terminalAt L σ b hn hg t (Driven.observed D L ω) = _
  unfold terminalAt
  change Boxes n (Driven.observed D L ω) at hv
  rw [Law.record_eq hv]
  change densityFinite (rawStage D L σ b hn hg t ω) = _
  apply FiniteMeasure.toMeasure_injective
  unfold densityFinite
  erw [dite_eq_left hf]
  exact eq.symm

def cutWindow (S : Set Point) (ms : MeasurableSet S) (U : Window δ) : Window δ :=
  ⟨U.carrier ∩ S,U.measurable.inter ms,
    (lt_of_le_of_lt (measure_mono inter_subset_left) U.finite.lt_top).ne⟩

def evalSide (N : Ω → Arr) (S : Set Point) (U : Window δ) (ω : Ω) := N ω (U.carrier ∩ S)

omit m [IsProbabilityMeasure P] in
theorem side_meas (N : Ω → Arr) {S : Set Point} (_ms : MeasurableSet S) :
    Measurable[⨆ s, finiteReads (evalSide (δ:=δ) N S) s] (fun ω => (N ω).restrict S) := by
  classical
  let M := ⨆ s, finiteReads (evalSide (δ:=δ) N S) s
  have em (U : Window δ) : Measurable[M] (evalSide (δ:=δ) N S U) := by
    let s : Finset (Window δ) := {U}
    have e : Measurable[M] (fun ω (i : s) => evalSide (δ:=δ) N S i ω) :=
      Measurable.of_comap_le (le_iSup (finiteReads (evalSide (δ:=δ) N S)) s)
    exact (measurable_pi_apply (⟨U,Finset.mem_singleton_self _⟩ : s)).comp e
  let : MeasurableSpace Ω := M
  apply Measure.measurable_of_measurable_coe
  intro B mb
  let W (k : ℕ) : Window δ :=
    ⟨B ∩ spanningSets (intensity δ) k,mb.inter (measurableSet_spanningSets _ _),
      (lt_of_le_of_lt (measure_mono inter_subset_right) (measure_spanningSets_lt_top _ _)).ne⟩
  have mono : Monotone (fun k => (W k).carrier ∩ S) := by
    intro i j hij z hz
    exact ⟨⟨hz.1.1,monotone_spanningSets _ hij hz.1.2⟩,hz.2⟩
  have e : (fun ω => (N ω).restrict S B) = fun ω => ⨆ k, evalSide (δ:=δ) N S (W k) ω := by
    funext ω
    unfold evalSide
    rw [Measure.restrict_apply mb,← mono.measure_iUnion]
    simp [W,← iUnion_inter,← inter_iUnion,iUnion_spanningSets]
  rw [e]
  exact Measurable.iSup (fun k => em (W k))

theorem split_independent {S T : Set Point} (ms : MeasurableSet S) (mt : MeasurableSet T)
    (ds : Disjoint S T) :
    IndepFun (fun ω => (D.N ω).restrict S) (fun ω => (D.N ω).restrict T) P := by
  refine indep_of_indep_of_le (readsIndependent
    (f:=evalSide (δ:=δ) D.N S) (g:=evalSide (δ:=δ) D.N T)
    (fun U => D.eval _ (U.measurable.inter ms)) (fun V => D.eval _ (V.measurable.inter mt)) ?_)
    (side_meas (δ:=δ) D.N ms).comap_le (side_meas (δ:=δ) D.N mt).comap_le
  intro s t
  have e := independentBlocks D (fun i : s => cutWindow S ms i.val)
    (fun j : t => cutWindow T mt j.val) fun i j =>
      disjoint_left.mpr fun z hz hz' => disjoint_left.mp ds hz.2 hz'.2
  have u : Measurable (fun f : s → ℕ => fun i => (f i : ℝ≥0∞)) := .of_discrete
  have v : Measurable (fun f : t → ℕ => fun i => (f i : ℝ≥0∞)) := .of_discrete
  exact (e.comp u v).congr
    ((ae_all_iff.mpr fun i : s => D.version (cutWindow S ms i.val)).mono
      fun ω h => funext fun i => (h i).symm)
    ((ae_all_iff.mpr fun j : t => D.version (cutWindow T mt j.val)).mono
      fun ω h => funext fun j => (h j).symm)

theorem actual_ind {S : Set Point} (ms : MeasurableSet S) :
    let μ := P.map (Driven.observed D L)
    μ.map (fun a => (part S a,part Sᶜ a)) = (μ.map (part S)).prod (μ.map (part Sᶜ)) := by
  have pull (B : Set Point) (mb : MeasurableSet B) :
      (part B ∘ Driven.observed D L) =
        Limit.select L ∘ (fun ω => (D.N ω).restrict (relabel L ⁻¹' B)) := by
    funext ω
    change ((D.N ω).restrict (markSet L) |>.map (relabel L)).restrict B = _
    simp only [Function.comp_apply, Limit.select]
    rw [Measure.restrict_map (relabel_meas L) mb, Measure.restrict_restrict (relabel_meas L mb),
      Measure.restrict_restrict (markSet_meas L),inter_comm]
  have ind : IndepFun (part S ∘ Driven.observed D L) (part Sᶜ ∘ Driven.observed D L) P := by
    rw [pull S ms,pull Sᶜ ms.compl]
    exact (split_independent D (relabel_meas L ms) (relabel_meas L ms.compl)
      (disjoint_left.mpr fun z h k => k h)).comp (Law.selection_meas L) (Law.selection_meas L)
  have ml : Measurable (part S) := rmeas ms
  have mr : Measurable (part Sᶜ) := rmeas ms.compl
  have mo := obs_meas D L
  dsimp only
  rw [Measure.map_map (ml.prodMk mr) mo,Measure.map_map ml mo,Measure.map_map mr mo]
  exact (indepFun_iff_map_prod_eq_prod_map_map (ml.comp mo).aemeasurable
    (mr.comp mo).aemeasurable).mp ind

theorem terminal_marginal [F.IsComplete P] (ht : 0 < t) :
    (P.map (Driven.observed D L)).map (terminalAt L σ b hn hg t) =
    P.map (rawPath D L σ b hn hg t) := by
  rw [Measure.map_map (terminal_meas L σ b hn hg t) (obs_meas D L)]
  apply Measure.map_congr
  filter_upwards [(boxes D L).1, Law.absent D L t, raw_trace D L σ b hn hg] with ω hv ha h
  have eq := (h t ht).1
  rw [Law.no_jump_mass ha,add_zero] at eq
  have hf : IsFiniteMeasure (Paths.densityMeasure (rawStage D L σ b hn hg t ω)) := by
    rw [← eq]
    infer_instance
  change terminalAt L σ b hn hg t (Driven.observed D L ω) = _
  unfold terminalAt
  change Boxes n (Driven.observed D L ω) at hv
  rw [Law.record_eq hv]
  change densityFinite (rawStage D L σ b hn hg t ω) = _
  apply FiniteMeasure.toMeasure_injective
  unfold densityFinite
  erw [dite_eq_left hf]
  exact eq.symm


end Aux
variable {n : ℕ} (σ : FiniteMeasure ℝ) {γ : ℝ} {t : ℝ≥0}
theorem price_of_nonneg_stable {α : Index} (hn2 : 2 ≤ n)
    (hg0 : 1/(α.val:ℝ) ≤ γ) (hg1 : γ < 1) {s r x y k : ℝ}
    (hs : 0 < s) (hr : s/2 ≤ r) (hupp : r < s)
    (htime : (t:ℝ) = s-r) (hne : x ≠ y) (hk : 0 ≤ k) :
    let A := madeDriver α
    let M := truncated α (by omega : 0 < n)
    let B := Scheme.power (α:=α.val)
    let Q := (sourceLaw α).map (Driven.observed A M)
    let J := (sourceLaw α).map (rawPath A M σ B (by omega) (stable_range α hg0 hg1) t)
    IsProbabilityMeasure (Q.prod Q) ∧
    ∃ U V W : Sample → Terminal, Measurable U ∧ Measurable V ∧ Measurable W ∧
      (Q.prod Q).map U = J ∧ (Q.prod Q).map V = J ∧ (Q.prod Q).map W = J ∧
      (Q.prod Q).map (fun z => (V z,W z)) = J.prod J ∧
      r^(-k) * lossTV (Q.prod Q) U V r x ≤ price σ s k x y ∧
      r^(-k) * lossTV (Q.prod Q) U W r y ≤ price σ s k y x := by
  intro A M B Q J
  have ht : 0 < t := by change (0:ℝ) < t; linarith
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (obs_meas A M).aemeasurable).mpr inferInstance
  have eq : Q.map (terminalAt M σ B (by omega) (stable_range α hg0 hg1) t) = J :=
    terminal_marginal A M σ B (by omega) (stable_range α hg0 hg1) ht
  refine ⟨inferInstance, ?_⟩
  rw [← eq]
  exact exists_stable σ hn2 hg0 hg1 hs hr hupp htime hne hk Q _
    (terminal_meas M σ B (by omega) (stable_range α hg0 hg1) t)
    (actual_ind A M (spatialSide_meas (open_side (side_cut x y)).measurableSet))
    (terminal_law A M σ B (by omega) (stable_range α hg0 hg1) ht)

#print axioms price_of_nonneg_stable

theorem price_of_nonneg_gaussian  (hn2 : 2 ≤ n)
    (hg0 : 1/(2:ℝ) ≤ γ) (hg1 : γ < 1) {s r x y k : ℝ}
    (hs : 0 < s) (hr : s/2 ≤ r) (hupp : r < s)
    (htime : (t:ℝ) = s-r) (hne : x ≠ y) (hk : 0 ≤ k) :
    let A := madeDriver auxiliaryIndex
    let M := atomic auxiliaryIndex (by omega : 0 < n)
    let B := Scheme.power (α:=2)
    let Q := (sourceLaw auxiliaryIndex).map (Driven.observed A M)
    let J := (sourceLaw auxiliaryIndex).map (rawPath A M σ B (by omega) (white_range hg0 hg1) t)
    IsProbabilityMeasure (Q.prod Q) ∧
    ∃ U V W : Sample → Terminal, Measurable U ∧ Measurable V ∧ Measurable W ∧
      (Q.prod Q).map U = J ∧ (Q.prod Q).map V = J ∧ (Q.prod Q).map W = J ∧
      (Q.prod Q).map (fun z => (V z,W z)) = J.prod J ∧
      r^(-k) * lossTV (Q.prod Q) U V r x ≤ price σ s k x y ∧
      r^(-k) * lossTV (Q.prod Q) U W r y ≤ price σ s k y x := by
  intro A M B Q J
  have ht : 0 < t := by change (0:ℝ) < t; linarith
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (obs_meas A M).aemeasurable).mpr inferInstance
  have eq : Q.map (terminalAt M σ B (by omega) (white_range hg0 hg1) t) = J :=
    terminal_marginal A M σ B (by omega) (white_range hg0 hg1) ht
  refine ⟨inferInstance, ?_⟩
  rw [← eq]
  exact exists_gaussian σ hn2 hg0 hg1 hs hr hupp htime hne hk Q _
    (terminal_meas M σ B (by omega) (white_range hg0 hg1) t)
    (actual_ind A M (spatialSide_meas (open_side (side_cut x y)).measurableSet))
    (terminal_law A M σ B (by omega) (white_range hg0 hg1) ht)

#print axioms price_of_nonneg_gaussian
theorem midpoint_mark_splice_stable {α : Index} (hn2 : 2 ≤ n)
    (hg0 : 1/(α.val:ℝ) ≤ γ) (hg1 : γ < 1) {s r x y : ℝ}
    (hs : 0 < s) (hr : s/2 ≤ r) (hupp : r < s)
    (hne : x ≠ y) :
    let t := (s-r).toNNReal
    let k := (3-α.val) / (2*(α.val-α.val*γ))
    let A := madeDriver α
    let M := truncated α (by omega : 0 < n)
    let B := Scheme.power (α:=α.val)
    let Q := (sourceLaw α).map (Driven.observed A M)
    let J := (sourceLaw α).map (rawPath A M σ B (by omega) (stable_range α hg0 hg1) t)
    IsProbabilityMeasure (Q.prod Q) ∧
    ∃ U V W : Sample → Terminal, Measurable U ∧ Measurable V ∧ Measurable W ∧
      (Q.prod Q).map U = J ∧ (Q.prod Q).map V = J ∧ (Q.prod Q).map W = J ∧
      (Q.prod Q).map (fun z => (V z,W z)) = J.prod J ∧
      r^(-k) * lossTV (Q.prod Q) U V r x ≤ price σ s k x y ∧
      r^(-k) * lossTV (Q.prod Q) U W r y ≤ price σ s k y x := by
  intro t k
  have ht : (t:ℝ) = s-r := Real.coe_toNNReal _ (sub_nonneg.mpr hupp.le)
  have hk : 0 ≤ k := by
    have h₁ : 0 < α.val := lt_trans zero_lt_one α.property.1
    have h₂ : α.val ≤ 2 := α.property.2.le
    exact div_nonneg (by linarith) (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (by simpa using mul_le_mul_of_nonneg_left hg1.le h₁.le)))
  exact price_of_nonneg_stable σ hn2 hg0 hg1 hs hr hupp ht hne hk

#print axioms midpoint_mark_splice_stable
theorem midpoint_mark_splice_gaussian  (hn2 : 2 ≤ n)
    (hg0 : 1/(2:ℝ) ≤ γ) (hg1 : γ < 1) {s r x y : ℝ}
    (hs : 0 < s) (hr : s/2 ≤ r) (hupp : r < s)
    (hne : x ≠ y) :
    let t := (s-r).toNNReal
    let k := (3-(2:ℝ)) / (2*((2:ℝ)-(2:ℝ)*γ))
    let A := madeDriver auxiliaryIndex
    let M := atomic auxiliaryIndex (by omega : 0 < n)
    let B := Scheme.power (α:=2)
    let Q := (sourceLaw auxiliaryIndex).map (Driven.observed A M)
    let J := (sourceLaw auxiliaryIndex).map (rawPath A M σ B (by omega) (white_range hg0 hg1) t)
    IsProbabilityMeasure (Q.prod Q) ∧
    ∃ U V W : Sample → Terminal, Measurable U ∧ Measurable V ∧ Measurable W ∧
      (Q.prod Q).map U = J ∧ (Q.prod Q).map V = J ∧ (Q.prod Q).map W = J ∧
      (Q.prod Q).map (fun z => (V z,W z)) = J.prod J ∧
      r^(-k) * lossTV (Q.prod Q) U V r x ≤ price σ s k x y ∧
      r^(-k) * lossTV (Q.prod Q) U W r y ≤ price σ s k y x := by
  intro t k
  have ht : (t:ℝ) = s-r := Real.coe_toNNReal _ (sub_nonneg.mpr hupp.le)
  have hk : 0 ≤ k := by
    have h₁ : 0 < (2:ℝ) := by norm_num
    have h₂ : (2:ℝ) ≤ 2 := le_rfl
    exact div_nonneg (by linarith) (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (by simpa using mul_le_mul_of_nonneg_left hg1.le h₁.le)))
  exact price_of_nonneg_gaussian σ hn2 hg0 hg1 hs hr hupp ht hne hk

#print axioms midpoint_mark_splice_gaussian
#check midpoint_mark_splice_stable
#check midpoint_mark_splice_gaussian
end SHEClosed.Actual.Takeover.Halfline.Marginal.MP
