import DotBias6.QFinite
import DotBias6.QApprox
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Stable.Laplace Unified.Local16 Unified.Tail Unified.BridgeScale
open scoped NNReal ENNReal RealInnerProductSpace Classical
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {a : Index}
  {P Q : Measure Ω} {R : Ω → ℝ≥0 → ℝ → ℝ} {r v T : ℝ≥0}
  {G : Set Ω} {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ} {l : ℝ}
  {A B : ℝ≥0∞}

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {D : MarkedPRM a P F}

variable {f : Ω × Point → ℝ}

theorem byTime_value (D : MarkedPRM a P F) {ω : Ω} (hω : ω ∈ G)
    (hz : ∀ z, z.2.1 ≤ r → f z = 0) {t : ℝ≥0} (ht : t ≤ v) (l : ℝ) :
    D.value ((futureSet r G).indicator (byTime v (fun z => f z/l))) t ω =
      D.value f t ω / l := by
  unfold MarkedPRM.value raw
  rw [sub_div,← integral_div,← integral_div]
  have h : EqOn (fun p : Point => (futureSet r G).indicator
      (byTime v (fun z => f z/l)) (ω,p)) (fun p => f (ω,p)/l) (before t) := by
    intro p hp
    have hu := (show p.1 ≤ t from hp).trans ht
    by_cases hs : r < p.1
    · simp [indicator,futureSet,hω,byTime,hu,hs]
    · simp [indicator,futureSet,hω,byTime,hu,hs,hz (ω,p) (le_of_not_gt hs)]
  exact congrArg₂ (· - ·) (setIntegral_congr_fun (before_meas t) h)
    (setIntegral_congr_fun (before_meas t) h)

theorem risk_mask (c : QCamp D Q R T) (hG : MeasurableSet[F r] G)
    (hf : ∀ z, |f z| ≤ |g z|) (hl : 0 < l) (v : ℝ≥0) :
    (∫⁻ ω, riskQ a R ((futureSet r G).indicator (byTime v (fun z => f z/l))) 1 ω ∂Q)
      ≤ ∫⁻ ω in G, riskQ a R g l ω ∂Q := by
  rw [← lintegral_indicator (F.le r G hG)]
  apply lintegral_mono
  intro ω
  by_cases hw : ω ∈ G
  · rw [indicator_of_mem hw]
    apply lintegral_mono
    intro p
    apply ENNReal.ofReal_le_ofReal
    apply fee_mono (by positivity) _ (c.nonneg _)
    by_cases hh : r < p.1 ∧ p.1 ≤ v
    · simpa [indicator,byTime,futureSet,hw,hh.1,hh.2,abs_div,abs_of_pos hl] using
        div_le_div_of_nonneg_right (hf (ω,p)) hl.le
    · by_cases hs : r < p.1
      · have ht : ¬p.1 ≤ v := fun h => hh ⟨hs,h⟩
        simp [byTime,indicator,futureSet,hw,hs,ht,div_nonneg (abs_nonneg _) hl.le]
      · simp [indicator,futureSet,hs,div_nonneg (abs_nonneg _) hl.le]
  · simp [riskQ,indicator,futureSet,hw,fee]

theorem tail_limit (hac : Q ≪ P) {u : ℕ → Ω × Point → ℝ}
    (hu : D.Converges u I) (hl : 0 < l)
    (he : ∀ n, Q (G ∩ {ω | ∃ t ≤ v, l/2 < |D.value (u n) t ω|}) ≤ B) :
    Q (G ∩ {ω | ∃ t ≤ v, l < |I t ω|}) ≤ B := by
  obtain ⟨j,_,hj⟩ := ucp_subsequence (f := fun n => D.value (u n)) (g := I) (hu v)
  let A := fun n : ℕ => G ∩ {ω | ∃ t ≤ v, l/2 < |D.value (u (j n)) t ω|}
  let E := fun n : ℕ => ⋂ k ≥ n, A k
  have hm : Monotone E := by
    intro m n h
    exact fun ω hω => mem_iInter₂.mpr fun k hk => mem_iInter₂.mp hω k (h.trans hk)
  refine le_trans (b := Q (⋃ n, E n)) (measure_mono_ae ?_) ?_
  · filter_upwards [hac.ae_le hj] with ω hw
    rintro ⟨hg,t,ht,h⟩
    have hx := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).eventually (gt_mem_nhds (half_pos hl))
    obtain ⟨n,hn⟩ := eventually_atTop.1 (hw.and hx)
    refine mem_iUnion.mpr ⟨n,mem_iInter₂.mpr fun k hk => ⟨hg,t,ht,?_⟩⟩
    have hu' := (hn k hk).1 t ht
    rw [abs_sub_comm] at hu'
    linarith [(hn k hk).2,abs_sub_abs_le_abs_sub (I t ω) (D.value (u (j k)) t ω)]
  · rw [hm.measure_iUnion]
    exact iSup_le fun n => (measure_mono (iInter₂_subset n le_rfl)).trans (he (j n))

theorem scalar_Q_tail (c : QCamp D Q R T) : ScalarTail D Q R T := by
  intro g I hi r v hr hv hz l hl G hG
  obtain ⟨u,hu,hw⟩ := approx_local c hi.predictable
    (fun z h => hz z (h.trans bot_le)) v hl
  apply tail_limit c.ac ((D.approx_iff hi.localCost hi.predictable hu I).mpr hi.isIntegral) hl
  intro n
  have h := finite_Q_tail c ((hw n).after c hG) hv
  refine le_trans (measure_mono ?_) (h.trans (mul_le_mul_right (risk_mask c hG (hu.dom n) hl v) _))
  rintro ω ⟨hω,t,ht,hh⟩
  refine ⟨t,ht,?_⟩
  have h0 (z : Ω × Point) (ht' : z.2.1 ≤ r) : u n z = 0 := by simpa [hz z ht'] using hu.dom n z
  rw [byTime_value D hω h0 ht l,abs_div,abs_of_pos hl,lt_div_iff₀ hl]
  linarith

#print axioms tail_limit
#print axioms scalar_Q_tail
end DotBias6
