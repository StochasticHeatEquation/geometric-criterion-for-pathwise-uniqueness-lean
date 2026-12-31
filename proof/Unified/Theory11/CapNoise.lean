import Unified.Theory11.Geometric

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

theorem cap_size (q : Cutoffs α M) (hv : ∀ n, Driven P N (q.d n) M T a (V n))
    (ia : Integrable (fun ω => ‖a ω‖^2) μ) (h : Approx μ T V X) :
    ∃ G, Covers μ X 0 T G := by
  obtain ⟨G,hi,hg⟩ := driven_budget (hv 0) (q.pos _) (q.lt _) ia
  obtain ⟨R,hr,_⟩ := h.error
  refine ⟨fun ω => 2 * (R 0 ω + |G ω|),⟨(((hr 0).1).add hi.abs).const_mul _,fun ω =>
    mul_nonneg (by norm_num) (add_nonneg ((hr 0).2.1 ω) (abs_nonneg _)),?_⟩⟩
  filter_upwards [(hr 0).2.2,hg] with ω hw hh u hu
  simp only [Pi.zero_apply,dist_zero_right]
  have he := dist_triangle (X ω u) (V 0 ω u) 0
  rw [dist_zero_right,dist_zero_right] at he
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) he 2,hw u hu,
    (hh u hu).trans (le_abs_self _),sq_nonneg (dist (X ω u) (V 0 ω u) - ‖V 0 ω u‖)]

omit [IsProbabilityMeasure μ] in
lemma cover_cut {R : Ω → ℝ} (h : Covers μ X Y T R) (τ : Ω → WithTop ℝ≥0) (ht : t ≤ T) :
    Covers μ (haltPath X τ) (haltPath Y τ) t R := by
  refine ⟨h.1,h.2.1,?_⟩
  filter_upwards [h.2.2] with ω hw u hu using hw _ ((cut_le _ _).trans (hu.trans ht))

lemma cap_mem (hM : 0 < M) (hs : s ≤ t) (ht : t ≤ T) (i : ↥D)
    (hc : ∀ ω, IsCadlag (X ω)) (hm : Measurable (field P s t 0 M i X))
    {S : Ω → ℝ} (hS : Covers μ X 0 T S) :
    MemLp (field P s t 0 M i X) 2 (μ.prod (intensity α)) := by
  obtain ⟨B,hb⟩ := P.lip
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  have hi := (charge_integral α P B hs i hM.le hS.1).1
  have hj := (charge_integral α P B hs i (le_refl 0) hS.1).1
  apply (hi.add hj).mono' ((hm.pow_const 2).aestronglyMeasurable)
  have hh := left_control (s := s) (X := X) (Y := 0)
    (ae_of_all μ fun ω => ⟨hc ω, IsCadlag.const⟩) ht i
    (R := S) ⟨hS.1,hS.2.1,hS.2.2.mono fun ω hw u hu => hw u (hu.trans ht)⟩ hS
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh] with p hp
  have hz : noise P s t 0 M i (fun _ => 0) p.2 = 0 := by simp [noise,P.zero]
  have he := noise_square (s := s) (t := t) P le_rfl le_rfl hM i hb
    (fun q => pre (X p.1) q.1 i) (fun _ => 0) p.2 hp.1 hp.2.1
    (fun h => by simpa only [sub_zero] using (hp.2.2 _ h).2) (fun h => (hp.2.2 _ h).2)
  rw [hz,sub_zero] at he
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact he

lemma rate_limit (q : Cutoffs α M) (P : Model D) (B : ℝ≥0) :
    Tendsto (fun n => rate α P B (q.d n)) atTop (𝓝 0) := by
  let : NullSingletonClass (marks α) := by unfold marks; infer_instance
  have he (n) : moment α (Ioc 0 (q.d n)) = ∫ z in Ioo 0 (q.d n), z ^ 2 ∂marks α :=
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm
  simp only [rate,he]
  simpa using ((small_second_limit α q.pos q.anti q.zero).const_mul P.l).const_mul
    ((B:ℝ)^2 / P.l^2)

lemma process_bound (N : MarkedPRM α μ F) {f g : Ω × Point → ℝ}
    (hp : MarkedPredictable F f) (hq : MarkedPredictable F g)
    (hf : MemLp f 2 (μ.prod (intensity α))) (hg : MemLp g 2 (μ.prod (intensity α)))
    (hτ : IsStoppingTime F τ) (u : ℝ≥0) :
    let Y := N.process (hp.stopped hτ) (stopped_memLp hτ hf) u -
      N.process (hq.stopped hτ) (stopped_memLp hτ hg) u
    Integrable (fun ω => Y ω ^ 2) μ ∧
      (∫ ω, Y ω ^ 2 ∂μ) ≤ ∫ p, (f p - g p)^2 ∂μ.prod (intensity α) := by
  have hk : MarkedPredictable F (f - g) := by
    let : MeasurableSpace ((ℝ≥0 × Ω) × ℝ × ℝ) := F.predictable.prod inferInstance
    unfold MarkedPredictable at hp hq
    exact hp.sub hq
  have ha := stopped_memLp hτ (hf.sub hg)
  have he := process_diff (N := N) (hp.stopped hτ) (hq.stopped hτ) (hk.stopped hτ)
    (stopped_memLp hτ hf) (stopped_memLp hτ hg) ha (by
      funext p
      by_cases h : p ∈ untilSet τ <;> simp [stopped,h]) u
  have hl := N.process_ae (hk.stopped hτ) ha u
  constructor
  · exact (Lp.memLp _).integrable_sq.congr ((he.trans hl).symm.mono fun ω hw => congrArg (· ^ 2) hw)
  · refine le_trans (integral_congr_ae (he.mono fun ω hw => congrArg (· ^ 2) hw)).le ?_
    rw [N.process_isometry]
    apply (setIntegral_le_integral ha.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)).trans
    apply integral_mono_ae ha.integrable_sq (hf.sub hg).integrable_sq
    filter_upwards with p
    by_cases h : p ∈ untilSet τ <;> simp [stopped,h,sq_nonneg]


omit [IsProbabilityMeasure μ] in
lemma identify_sq {U : ℕ → Ω → ℝ} {W Z : Ω → ℝ} {r : ℕ → ℝ}
    (hi : ∀ n, Integrable (fun ω => (W ω - U n ω)^2) μ)
    (he : ∀ n, (∫ ω, (W ω - U n ω)^2 ∂μ) ≤ r n)
    (hr : Tendsto r atTop (𝓝 0)) (hu : ∀ᵐ ω ∂μ, Tendsto (fun n => U n ω) atTop (𝓝 (Z ω))) :
    Z =ᵐ[μ] W := by
  let g := fun n ω => ENNReal.ofReal ((W ω - U n ω)^2)
  have hm (n) : AEMeasurable (g n) μ := (hi n).aemeasurable.ennreal_ofReal
  have hl : Tendsto (fun n => ∫⁻ ω, g n ω ∂μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => ENNReal.ofReal (r n)) atTop (𝓝 0) by
        simpa using (ENNReal.tendsto_ofReal hr)) (fun _ => bot_le)
    intro n
    dsimp only [g]
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (he n)
  have hz := (lintegral_eq_zero_iff' (AEMeasurable.liminf hm)).mp
    (le_bot_iff.mp ((lintegral_liminf_le' hm).trans hl.liminf_eq.le))
  filter_upwards [hu,hz] with ω hw hh
  have h := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := W ω) |>.sub hw).pow 2)
  have h0 : ENNReal.ofReal ((W ω - Z ω)^2) = 0 := h.liminf_eq.symm.trans hh
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (ENNReal.ofReal_eq_zero.mp h0) (sq_nonneg _)))).symm

theorem cap_integral (q : Cutoffs α M) (hv : ∀ n, Driven P N (q.d n) M T a (V n))
    (ia : Integrable (fun ω => ‖a ω‖^2) μ) (h : Approx μ T V X)
    (hx : Regular F a X) (hτ : IsStoppingTime F τ) (hs : s ≤ t) (ht : t ≤ T)
    (i : ↥D) (hp : MarkedPredictable F (field P s t 0 M i (haltPath X τ)))
    (hf : MemLp (field P s t 0 M i (haltPath X τ)) 2 (μ.prod (intensity α))) (u : ℝ≥0)
    {Z : Ω → ℝ}
    (hz : ∀ᵐ ω ∂μ, Tendsto (fun n => N.process ((halt_pred (hv n) hτ s t i).stopped hτ)
      (stopped_memLp hτ (halt_mem (hv n) hτ (q.pos n) (q.lt n) ia s ht i)) u ω)
      atTop (𝓝 (Z ω))) :
    Z =ᵐ[μ] N.process (hp.stopped hτ) (stopped_memLp hτ hf) u := by
  obtain ⟨B,hb⟩ := P.lip
  obtain ⟨S,hS⟩ := cap_size q hv ia h
  obtain ⟨R,hR,hr⟩ := h.error
  have hd (n) := process_bound N hp (halt_pred (hv n) hτ s t i) hf
    (halt_mem (hv n) hτ (q.pos n) (q.lt n) ia s ht i) hτ u
  apply identify_sq (r := fun n =>
    ((t:ℝ)-s) * rate α P B M * (∫ ω, R n ω ∂μ) +
    ((t:ℝ)-s) * rate α P B (q.d n) * (∫ ω, S ω ∂μ)) (fun n => (hd n).1) _ _ hz
  · intro n
    have hc := left_control (s := s) (X := haltPath X τ) (Y := haltPath (V n) τ)
      (ae_of_all μ fun ω => ⟨halt_cadlag (hx.paths ω) _,halt_cadlag ((hv n).paths ω) _⟩)
      ht i (cover_cut (hR n) τ ht) (cover_cut hS τ le_rfl)
    exact (hd n).2.trans (gap_budget P α hb hs le_rfl (q.pos n).le (q.lt n) i
      (v := fun ω => pre (haltPath X τ ω)) (w := fun ω => pre (haltPath (V n) τ ω))
      (hR n).1 hS.1 hc (hf.sub (halt_mem (hv n) hτ (q.pos n) (q.lt n) ia s ht i)))
  · simpa using (hr.const_mul (((t:ℝ)-s) * rate α P B M)).add
      (((rate_limit q P B).const_mul ((t:ℝ)-s)).mul_const (∫ ω, S ω ∂μ))


end Unified.Theory11
