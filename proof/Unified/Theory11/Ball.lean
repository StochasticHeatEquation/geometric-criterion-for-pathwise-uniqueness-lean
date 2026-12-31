import Unified.Theory11.Original

noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {ε M : ℝ} {s t T : ℝ≥0}
    {ms : List (Mark D)} {S : Finset Point} {ν : Measure Point}

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X : Ω → Path D}
    {x : Path D} {a : Ω → State D} {A : State D × ℝ → State D}

variable {V : ℕ → Ω → Path D} {τ : Ω → WithTop ℝ≥0} {Y : Ω → Path D}

def ballStop (a : Ω → State D) (k : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  if ‖a ω‖ ≤ k then ⊤ else 0

lemma ball_stop (ha : Measurable[F 0] a) (k : ℕ) : IsStoppingTime F (ballStop a k) := by
  intro u
  have h : MeasurableSet[F 0] {ω | ‖a ω‖ ≤ k} := by
    let : MeasurableSpace Ω := F 0
    exact measurableSet_le ha.norm measurable_const
  convert F.mono bot_le _ h.compl using 1
  ext ω
  by_cases hw : ‖a ω‖ ≤ k
  · simp [ballStop,hw]
    exact (WithTop.coe_lt_top u).not_ge
  · simp [ballStop,hw]
    exact bot_le

omit m in
lemma pre_on_window {y : Path D} (hx : IsCadlag x) (hy : IsCadlag y)
    (h : EqOn x y (Iic T)) (hs : 0 < s) (ht : s ≤ T) :
    pre x s = pre y s := by
  have : NeBot (𝓝[<] s) := nhdsLT_neBot_of_exists_lt ⟨_,hs⟩
  apply tendsto_nhds_unique (hx.tendsto_nhdsLT_leftLim s)
  apply (hy.tendsto_nhdsLT_leftLim s).congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact (h (mem_Iic.mpr ((show v < s from hv).le.trans ht))).symm

omit m in
lemma field_eq_window (P : Model D) (i : ↥D) {ω : Ω} (hx : IsCadlag (X ω))
    (hy : IsCadlag (Y ω)) (h : EqOn (X ω) (Y ω) (Iic T)) (ht : t ≤ T)
    (s : ℝ≥0) (ε M : ℝ) (p : Point) :
    field P s t ε M i X (ω,p) = field P s t ε M i Y (ω,p) := by
  by_cases hp : p.1 ∈ Ioc s t
  · have he := pre_on_window hx hy h (lt_of_le_of_lt bot_le hp.1) (hp.2.trans ht)
    simp only [field,noise,he]
  · simp [field,noise,hp]

variable {g f : Ω × Point → ℝ} {I Z : ℝ≥0 → Ω → ℝ}

lemma integral_agree_ball [F.IsComplete μ] (hi : Compensated N g I)
    (L : Localization α μ F g) (hI : ∀ ω, IsCadlag (fun t => I t ω))
    (k : ℕ) (hk : IsStoppingTime F (ballStop a k))
    (hp : MarkedPredictable F f) (hf : MemLp f 2 (μ.prod (intensity α)))
    (he : stopped (ballStop a k) g =ᵐ[μ.prod (intensity α)] stopped (ballStop a k) f)
    (hz : ∀ᵐ ω ∂μ, IsCadlag (fun t => Z t ω))
    (hv : ∀ t, Z t =ᵐ[μ] N.process hp hf t) :
    ∀ᵐ ω ∂μ, ‖a ω‖ ≤ k → ∀ t, I t ω = Z t ω := by
  let J := fun t ω => if ‖a ω‖ ≤ k then Z t ω else I t ω
  have hJ : ∀ᵐ ω ∂μ, IsCadlag (fun t => J t ω) := by
    filter_upwards [hz] with ω hw
    by_cases h : ‖a ω‖ ≤ k
    · simpa only [J,h,ite_true] using hw
    · simpa only [J,h,ite_false] using hI ω
  have hs := (stopped_memLp hk hf).ae_eq he.symm
  have hIJ (t) : I t =ᵐ[μ] J t := by
    filter_upwards [hi.isIntegral.localized_eq hi.predictable L t,
      N.localized_agrees hi.predictable L hk hs t,
      N.process_stopped_agrees hp hf hk t,hv t] with ω hw hu hb h
    by_cases ha : ‖a ω‖ ≤ k
    · have hle : (t : WithTop ℝ≥0) ≤ ballStop a k ω := by rw [ballStop,ite_eq_left ha]; exact le_top
      have eq : N.process (hi.predictable.stopped hk) hs =
          N.process (hp.stopped hk) (stopped_memLp hk hf) := by
        unfold MarkedPRM.process
        rw [N.integral_congr _ _ _ _ he]
      simp only [J,ha,ite_true,hw,hu hle,eq,hb hle,h]
    · simp [J,ha]
  filter_upwards [cadlag_indistinguishable (ae_of_all μ hI) hJ hIJ] with ω hw ha t
  simpa only [J,ha,ite_true] using hw t

variable {L : Scheme P α M T} {H : History L N}

lemma square_stops (hx : LocalStrong H a X) (i : ↥D) :
    Nonempty (Localization α μ F (field P 0 T 0 M i X)) := by
  have ha : Measurable[F 0] a := by rw [← funext hx.reg.starts]; exact hx.reg.adapted 0
  obtain ⟨V,hv,hh⟩ := hx.layers
  refine ⟨ballStop a,ball_stop ha,?_,?_⟩
  · intro k
    obtain ⟨_,hf,_⟩ := (hv k).layer.equation 0 T bot_le le_rfl i
    apply (stopped_memLp (ball_stop ha k) hf).ae_eq
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh] with z hz
    by_cases hw : z ∈ untilSet (ballStop a k)
    · have hk : ‖a z.1‖ ≤ k := by
        by_contra hn
        have he := hw.2
        rw [ballStop,ite_eq_right hn] at he
        exact (not_le_of_gt hw.1) (WithTop.coe_le_coe.mp he)
      rw [stopped,stopped,indicator_of_mem hw,indicator_of_mem hw]
      exact (field_eq_window P i (hx.reg.paths z.1) ((hv k).reg.paths z.1)
        (hz k hk).1 le_rfl 0 0 M z.2).symm
    · simp [stopped,hw]
  · intro t
    filter_upwards with ω
    obtain ⟨k,hk⟩ := exists_nat_ge ‖a ω‖
    exact ⟨k,by rw [ballStop,ite_eq_left hk]; exact le_top⟩

/-- The local L² versions are pasted on initial balls. Each identity is on
one event for every time, so a random evaluation is legitimate. -/
theorem local_balance [F.IsComplete μ] [F.IsRightContinuous] (hx : LocalStrong H a X)
    (i : ↥D) :
    ∃ I, Compensated N (field P 0 T 0 M i X) I ∧
      ∀ᵐ ω ∂μ, ∀ u ≤ T, I u ω = X ω u i - a ω i -
        ∫ v in Ioc 0 u, drift P (compensation α M) (X ω v) i ∂clock := by
  have ha : Measurable[F 0] a := by rw [← funext hx.reg.starts]; exact hx.reg.adapted 0
  obtain ⟨K⟩ := square_stops hx i
  have hp := adapted_pred hx.reg.adapted hx.reg.paths P 0 M 0 T i
  obtain ⟨I,hi,_,_,hc⟩ := (N.exists_compensated_iff hp).mpr K.cost_finite
  refine ⟨I,hi,?_⟩
  obtain ⟨V,hv,hh⟩ := hx.layers
  have he (k : ℕ) : ∀ᵐ ω ∂μ, ‖a ω‖ ≤ k → ∀ u ≤ T, I u ω = X ω u i - a ω i -
      ∫ v in Ioc 0 u, drift P (compensation α M) (X ω v) i ∂clock := by
    obtain ⟨hq,hf,Z,hz,hu,hb⟩ := (hv k).layer.equation 0 T bot_le le_rfl i
    have hs := (hv k).layer.stop
    have hj : stopped (ballStop a k) (field P 0 T 0 M i X) =ᵐ[μ.prod (intensity α)]
        stopped (ballStop a k) (stopped (fun _ => ⊤) (field P 0 T 0 M i (V k))) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh] with z hz'
      by_cases hw : z ∈ untilSet (ballStop a k)
      · have hk : ‖a z.1‖ ≤ k := by
          by_contra hn
          have hd := hw.2
          rw [ballStop,ite_eq_right hn] at hd
          exact (not_le_of_gt hw.1) (WithTop.coe_le_coe.mp hd)
        have ht : z ∈ untilSet (fun _ => ⊤) := ⟨hw.1,le_top⟩
        simp only [stopped,indicator_of_mem hw,indicator_of_mem ht]
        exact field_eq_window P i (hx.reg.paths z.1) ((hv k).reg.paths z.1)
          (hz' k hk).1 le_rfl 0 0 M z.2
      · simp [stopped,hw]
    have ha' := integral_agree_ball hi K hc k (ball_stop ha k) (hq.stopped hs)
      (stopped_memLp hs hf) hj hz hu
    filter_upwards [hh,hb,ha'] with ω hw hd h hk u htu
    have heq := (hw k hk).1
    rw [h hk u,(hd u ⟨bot_le,htu⟩).2,← heq (mem_Iic.mpr htu),
      ← heq (mem_Iic.mpr (show (0:ℝ≥0) ≤ T from bot_le)),hx.reg.starts]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro v hv'
    simp only [velocity,le_top,ite_true,heq (mem_Iic.mpr (hv'.2.trans htu))]
  filter_upwards [ae_all_iff.mpr he] with ω hw
  obtain ⟨k,hk⟩ := exists_nat_ge ‖a ω‖
  exact hw k hk

end Unified.Theory11
