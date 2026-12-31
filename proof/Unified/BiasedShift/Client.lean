import Unified.BiasedShift.TailInterface

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology Unified.Theory15.AfterCut RealInnerProductSpace
open SHEClosed.Conditional (Scheme)
namespace Unified.BiasedShift
open Unified.Local16 ClockRoot Window05
open SHEG14.SharpWeighted Unified.Theory15.AfterCut

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {Q : Measure Ω} {α γ D : ℝ} {r s δ : ℝ≥0}
  {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
  {c : Scheme α} {d : Driver P F α}

theorem fixed_level_event_test (h : Range α γ) (hs : 0 < s) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hT : time r s δ ≤ 2) (hD : 31+(δ:ℝ) ≤ D) (hD' : D ≤ 34)
    (hp : SchemePath d c γ μ X u) (hQ : Q ≪ P)
    {R : ℝ≥0 → Ω → ℝ → ℝ} (hR : Unified.Tail.Pred F R)
    (hRfin : ∀ᵐ ω ∂Q, Unified.Tail.clock α r (time r s δ) R ω ≠ ∞)
    {C : ℝ} (hC : 0 ≤ C) (hTail : CompensatedTail d Q R C)
    {l A : ℝ} (hl : 0 < l) (hA : 0 < A) {G : Set Ω} (hG : MeasurableSet[F r] G) :
    Q (G ∩ {ω | 1+(Unified.Tail.clock α r (time r s δ) R ω).toReal < A ∧
      ∃ v ≤ δ, l < |normalizedInc X r s α γ D v ω|}) ≤
      ENNReal.ofReal (C*tailFactor α*tailBudget α l (capLevel α γ δ l) A)*Q G := by
  obtain ⟨_,_,hx⟩ := Window05.original_inputs hp
  have hd : 0 < D := by linarith [δ.val_nonneg]
  have hDlt : (δ:ℝ) < D := by linarith
  have hDsmall : 1+(δ:ℝ) ≤ D := by linarith
  have hrt : r < time r s δ := by
    unfold time
    exact lt_add_of_pos_right _ (mul_pos hs hδ)
  let τ := jointStop r δ hs c γ D X u R l A
  let σ := fun ω => time r s (τ ω)
  have hτ : IsStoppingTime (segment F r s) (fun ω => (τ ω:WithTop ℝ≥0)) :=
    jointStop_stop hs hd hx.adapted hx.predictable hR l A
  have hτle : ∀ ω, τ ω ≤ δ := jointStop_le r δ hs c γ D X u R l A
  have hσ : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0)) := translate_stop hs hτ
  have hσle : ∀ ω, r ≤ σ ω ∧ σ ω ≤ time r s δ :=
    fun ω => ⟨le_self_add,time_mono r s (hτle ω)⟩
  let b := capLevel α γ δ l
  have hb : 0 ≤ b := (capLevel_pos hδ hl).le
  let g := test hs c γ D X u r τ
  let Gv := segmentG r hs hD c γ X u τ
  have hg : Unified.Tail.Pred (segment F r s) g := test_pred hx.adapted hx.predictable hs c γ hd hτ
  have hGv : Unified.Tail.Pred (segment F r s) Gv := segmentG_pred hx.adapted hx.predictable hs hD hτ
  obtain ⟨_,_,_,_,_,J,hJ,_,hread⟩ :=
    regularized_backward_increment hp hs hδ hδ' hT hDlt hτ hτle hQ
  obtain ⟨I,hI,hJI⟩ := hJ
  obtain ⟨_,_,_,_,_,_,N,hN,_,hpre⟩ :=
    stopped_weighted_convolution hp hs hδ hδ' hT hD hD' hτ hτle hQ
  have hI0 : ∀ᵐ ω ∂Q, I r ω = 0 := by
    filter_upwards [hread] with ω hw
    have hj := hJI ω 0 bot_le
    rw [time_zero] at hj
    have hh := hw 0 bot_le
    rw [min_eq_left (show (0:ℝ≥0) ≤ τ ω from bot_le),sub_self,zero_div] at hh
    exact hj.symm.trans hh.symm
  have hI_pred : Unified.Tail.Pred F (restore r s δ α g) := by
    rw [← restoreV_scalar]
    exact restoreV_pred hs hg
  have hN_pred : Unified.Tail.Pred F (restoreH r s δ α Gv) := restoreV_pred hs hGv
  have hI_supp : SupportStopped r σ (restore r s δ α g) := by
    rw [← restoreV_scalar]
    exact restoreV_support hs (fun t ω y ht => by simp [g,test,ht])
  have hN_supp : SupportStopped r σ (restoreH r s δ α Gv) :=
    restoreV_support hs (fun t ω y ht => by simp [Gv,segmentG,ht])
  have hIclock (ω : Ω) : Unified.Tail.clock α r (time r s δ) (restore r s δ α g) ω ≤ ENNReal.ofReal b := by
    rw [← restoreV_scalar,restoreV_clock (a_pos h) hs hg,test_clock_eq h hs c hx.adapted hx.predictable hd τ hτ hτle]
    exact jointStop_scalar_cap r δ hs c γ D X u R l A ω
  have hNclock (ω : Ω) : Unified.Tail.clock α r (time r s δ) (restoreH r s δ α Gv) ω ≤
      ENNReal.ofReal (normC^α*b) := by
    change Unified.Tail.clock α r (time r s δ) (restoreV r s δ α Gv) ω ≤ _
    rw [restoreV_clock (a_pos h) hs hGv]
    have h1 := segmentG_clock_bound (X:=X) (u:=u) (r:=r) h hs hD hD' hδ' c τ ω
    have h2 : Unified.Tail.clock α 0 δ g ω ≤ ENNReal.ofReal b := by
      rw [← restoreV_clock (a_pos h) hs hg,restoreV_scalar]
      exact hIclock ω
    apply (h1.trans (mul_le_mul_right h2 _)).trans_eq
    rw [ENNReal.ofReal_rpow_of_nonneg normC_pos.le (a_pos h).le,← ENNReal.ofReal_mul (Real.rpow_nonneg normC_pos.le _)]
  have hRclock : ∀ᵐ ω ∂Q, Unified.Tail.clock α r (σ ω) R ω ≤ ENNReal.ofReal A :=
    ae_of_all _ (jointStop_relative_cap (c:=c) (γ:=γ) (D:=D) (X:=X) (u:=u) (δ:=δ) (a_pos h) hs R hR l A)
  have htI := hTail.scalar r (time r s δ) σ (restore r s δ α g) I b A l
    hrt hT hσ hσle hI_pred hI_supp hI hI0 hb hA.le hl (ae_of_all _ hIclock) hRclock G hG
  have htN := hTail.hilbert r s δ σ Gv N (normC^α*b) A l hrt hT hσ hσle
    hN_pred hN_supp hN (mul_nonneg (Real.rpow_nonneg normC_pos.le _) hb) hA.le hl
    (ae_of_all _ hNclock) hRclock G hG
  let S := G ∩ {ω | ∃ t ∈ Icc r (time r s δ), l < |I t ω|}
  let H := G ∩ {ω | ∃ t ∈ Icc r (time r s δ), l < ‖N t ω‖}
  have hsub : (G ∩ {ω | 1+(Unified.Tail.clock α r (time r s δ) R ω).toReal < A ∧
      ∃ v ≤ δ, l < |normalizedInc X r s α γ D v ω|}) ≤ᵐ[Q] S ∪ H := by
    filter_upwards [hQ.ae_le (segmentAmp_finite (r:=r) h hs hDsmall hp),hRfin,hread,hpre] with ω hf hRf hreadω hpreω hw
    obtain hJbad|hNbad := stop_event_split h hs hD hD' hδ hδ' hx.adapted hx.predictable hR l A hl hA ω
      J N hf hRf hw.2.1 hreadω hpreω hw.2.2
    · left
      obtain ⟨v,hv,hvbad⟩ := hJbad
      exact ⟨hw.1,time r s v,⟨le_self_add,time_mono r s hv⟩,by rwa [← hJI ω v hv]⟩
    · right
      exact ⟨hw.1,time r s δ,⟨hrt.le,le_rfl⟩,hNbad⟩
  refine (measure_mono_ae hsub).trans ((measure_union_le S H).trans ?_)
  refine (add_le_add htI htN).trans ?_
  rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg hC (tailBudget_nonneg hl hb hA.le))
    (mul_nonneg hC (tailBudget_nonneg hl (mul_nonneg (Real.rpow_nonneg normC_pos.le _) hb) hA.le))]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (tailBudget_combined h hl hb hA.le) hC

end Unified.BiasedShift
