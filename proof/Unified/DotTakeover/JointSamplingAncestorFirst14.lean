import Unified.DotTakeover.JointSamplingFirst
import Unified.DotTakeover.Ancestor.ThresholdPhysical30

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.JointSampling
open Unified.VisitPair Unified.VisitPair.FirstSampling
open Unified.ManyLog (Data Sampling LogGain Bad cap level cap_lim cap_mono counterfamilies)
open Unified.Local16.Window05 (massPower)
open Unified.DotTakeover.Occupation (OriginalRelativeShort)
open Unified.DotTakeover.SampleUpper (ordinaryRealizedKernel innerTest)
open SHEG14.FirstHit (PaperGrid)
open G23.Sampling
universe w
set_option maxHeartbeats 1600000


/-- The SAME physical pair sequence also meets the entire cofinal prefix
of actual dyadic ancestor cuts. No independent regularization sequence. -/
def SelectedAncestorRate {α γ : ℝ} (p : ℕ→ManyLog.Pair.{w} α γ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ e : ℕ→ℝ,
    (∀ n, 0 < e n) ∧ Tendsto e atTop (𝓝 0) ∧
    Tendsto (fun n => e n/(p n).m) atTop (𝓝 0) ∧
    (∀ n, (p n).m ≤ 1) ∧
    ∀ n, Unified.AncestorThreshold30.Stage.{w} γ C (e n) n (p n).coef

theorem sequence_for_window_short_ancestor {α γ H C₂ c C : ℝ}
    (d : Data α γ) (hH : 32≤H) (hc : 0<c) (hC : 0<C)
    (win : FirstWindow.{w} α γ H C₂ c C)
    (D0 : ℝ≥0) (hD0 : 4≤D0) {b R : ℝ} (hb : 0<b) (hR : 8≤R)
    (extra : ℕ→List Profile.{w+1}) (fail : ¬LogGain.{w} α γ d.C d.G) :
    ∃ p : ℕ→ManyLog.Pair.{w} α γ,
      Sampling d p cap ∧ ManyLog.MaxSmall p ∧
      (∀ i, ManyLog.Small p (extra i)) ∧
      (∀ n, ∀ i≤n, FirstAt.{w} (p n).coef γ (_root_.Unified.ManyLog.unitTime D0 i)
        H C₂ c C (rate n*(p n).m)) ∧
      (∀ i, FirstRate p (_root_.Unified.ManyLog.unitTime D0 i) H C₂ c C) ∧
      (∀ I : Finset ℕ, ∃ r : ℕ→ℝ, (∀ n, 0≤r n) ∧ Tendsto r atTop (𝓝 0) ∧
        ∀ n, ∀ i∈I, c * ancestor (p n) (ManyLog.h i) (_root_.Unified.ManyLog.unitTime D0 i) H C₂ - r n ≤
          observed (p n) (ManyLog.h i) (_root_.Unified.ManyLog.unitTime D0 i) H (c/2) C) ∧
      SelectedShortRate d.admissible p D0 b R ∧ SelectedAncestorRate p := by
  choose m₀ pos _ rich using counterfamilies d fail
  obtain ⟨Cshort,hCs,e,ξ,M,he,he0,hed,hpos,short⟩ :=
    physical_common_thresholds.{w} d.admissible D0 hD0 hb hR m₀ pos

  obtain ⟨CA,hCA,Hanc⟩ := Unified.AncestorThreshold30.cofinal_thresholds.{w}
    ⟨d.admissible.lower,d.admissible.upper⟩ ⟨d.admissible.power,d.admissible.sub⟩
  obtain ⟨eA,ξA,MA,heA,he0A,hrA,hr0A,hposA,hξA,hMA,stage⟩ := Hanc m₀ pos
  let family := fun n => {p : ManyLog.Pair.{w} α γ // Bad d n (m₀ n) p ∧
    Unified.Laplace30.ShortTransfer.atThreshold p.coef (ξ n) (M n) ∧
    Unified.Laplace30.ShortTransfer.atThreshold p.coef (ξA n) (MA n)}
  let q := fun n (a : family n) => a.val
  have hr : ∀ n δ R', 0<δ → 0<R' →
      ∃ i : family n, Within δ R' (q n i).coef.ξ (q n i).coef.A := by
    intro n δ R' hδ hR'
    obtain ⟨p,hp,hbad⟩ := rich n (min δ (min (ξ n) (ξA n))) (max R' (max (M n) (MA n)))
      (lt_min hδ (lt_min (hpos n).1 (hposA n).1)) (hR'.trans_le (le_max_left _ _))
    have hboth : Unified.Laplace30.ShortTransfer.atThreshold p.coef
        (min (ξ n) (ξA n)) (max (M n) (MA n)) :=
      ⟨hp.2.1.trans (min_le_right _ _),
        (Icc_subset_Icc (neg_le_neg (le_max_right R' _))
          (le_max_right _ _)).trans hp.2.2⟩
    refine ⟨⟨p,hbad,Unified.AncestorThreshold30.intersection.mp hboth⟩,?_⟩
    exact hp.weaken (min_le_left _ _) (le_max_left _ _)
  have hd0 : 1≤(D0:ℝ) := by exact_mod_cast ((by norm_num : (1:ℝ≥0)≤4).trans hD0)
  obtain ⟨a,key,first,ord,other⟩ := select_first win (zero_lt_one.trans_le hd0) extra q
    pos (fun _ i => i.property.1.2.1) hr
  let p := fun n => q n (a n)
  have bad (n) : Bad d n (m₀ n) (p n) := (a n).property.1
  have lim : Tendsto rate atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have l₀ : Tendsto level atTop (𝓝 0) := by
    unfold level
    simpa only [zero_div] using lim.div_const (2:ℝ)
  have sample : Sampling d p cap := by
    refine ⟨cap_mono,cap_lim,?_,fun n => (bad n).1,fun n => (bad n).2.2.2,?_,?_⟩
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l₀
        (fun n => (p n).m_pos.le) (fun n => (bad n).2.2.1)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
        (fun n => (p n).coef.pos.le) (fun n => (key n).2.1)
    · intro R'
      filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
        (eventually_ge_atTop R')] with n hn
      have hR' : R' ≤ (n:ℝ)+1 := by linarith
      exact (Icc_subset_Icc (neg_le_neg hR') hR').trans (key n).2.2
  have hshortseq : ∀ᶠ n in atTop,
      Unified.Laplace30.ShortTransfer.atThreshold (p n).coef (ξ n) (M n) :=
    Eventually.of_forall fun n => (a n).property.2.1
  have hrate : SelectedShortRate d.admissible p D0 b R := by
    refine ⟨Cshort,hCs,e,he,he0,relative_error_of_lower pos he (fun n => (bad n).2.1) hed,?_⟩
    exact short (fun n => (p n).coef) hshortseq
  have hAncestor : SelectedAncestorRate p :=
    ⟨CA,hCA,eA,heA,he0A,hr0A (fun n => (p n).m) (fun n => (bad n).2.1),
      fun n => (bad n).2.2.1.trans (Unified.ManyLog.level_mem n).2.le,
      fun n => stage n (p n).coef (a n).property.2.2.1 (a n).property.2.2.2⟩
  exact ⟨p,sample,sampling_tail sample,other,first,ord,
    sampled_observations hH hc hC hd0 p d.admissible cap_lim sample.mass sample.low first,hrate,hAncestor⟩

/-- All leading first-observation constants are actual and selected
before n, i, starts and centers. Under only the original negated
log-gain hypothesis the SAME physical sequence meets all original
sampling and short-Laplace relative error interfaces. -/
theorem first_short_ancestor_from_failure {α γ H : ℝ} (d : Data α γ)
    (hH : 32≤H) (C₂ : ℝ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ FirstWindow.{w} α γ H C₂ c C ∧
      ∀ (D0 : ℝ≥0), 4≤D0 → ∀ (b R : ℝ), 0<b → 8≤R →
      ∀ (extra : ℕ→List Profile.{w+1}), ¬LogGain.{w} α γ d.C d.G →
      ∃ p : ℕ→ManyLog.Pair.{w} α γ,
        Sampling d p cap ∧ ManyLog.MaxSmall p ∧
        (∀ i, ManyLog.Small p (extra i)) ∧
        (∀ n, ∀ i≤n, FirstAt.{w} (p n).coef γ (_root_.Unified.ManyLog.unitTime D0 i)
          H C₂ c C (rate n*(p n).m)) ∧
        (∀ i, FirstRate p (_root_.Unified.ManyLog.unitTime D0 i) H C₂ c C) ∧
        (∀ I : Finset ℕ, ∃ r : ℕ→ℝ, (∀ n, 0≤r n) ∧ Tendsto r atTop (𝓝 0) ∧
          ∀ n, ∀ i∈I, c * ancestor (p n) (ManyLog.h i) (_root_.Unified.ManyLog.unitTime D0 i) H C₂ - r n ≤
            observed (p n) (ManyLog.h i) (_root_.Unified.ManyLog.unitTime D0 i) H (c/2) C) ∧
        SelectedShortRate d.admissible p D0 b R ∧ SelectedAncestorRate p := by
  have ok := d.admissible
  obtain ⟨c,C,hc,hC,win⟩ := first_window_actual.{w} (α:=α) (γ:=γ)
    ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩ hH C₂
  exact ⟨c,C,hc,hC,win,fun D0 hD0 b R hb hR =>
    sequence_for_window_short_ancestor d hH hc hC win D0 hD0 hb hR⟩

end Unified.DotTakeover.JointSampling
#print axioms Unified.DotTakeover.JointSampling.sequence_for_window_short_ancestor
#print axioms Unified.DotTakeover.JointSampling.first_short_ancestor_from_failure
