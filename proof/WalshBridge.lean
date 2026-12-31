import Unified.Local20.StablePositive

/-! Recover a same-W weighted solution directly from baseline sources.
The sign reduction uses a countable dense family of deterministic heat
starts. The conditioning algebra is F 0 throughout. Adapted from
LipWhite, PastJump, JumpFixed, Contraction and RemoveCut at 710c9d1. -/
noncomputable section
open MeasureTheory Filter Topology Set SheTheorem TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace
namespace Unified.Local20.DC30
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert} {W : WhiteNoise P F}
    {b X Y H : Ω → Field} {S T : Ω → Hilbert}
    {M N : ℝ≥0 → Ω → Hilbert} {ξ : Ω → FiniteMeasure ℝ}

private theorem stop_at_cut {H : ℝ≥0 → Ω → ℝ → ℝ} (W : WhiteNoise P F) {t : ℝ≥0} (p : PredictableField F H) (f : LocallySquareIntegrable P H)
    (hz : ∀ s ω y, t < s → H s ω y = 0) (T : ℝ≥0) :
    localIntegral W p f T =ᵐ[P] localIntegral W p f (min t T) := by
  have h (n : ℕ) := p.isStoppingTime_energyStop n
  have g (n : ℕ) := p.memLp_energyStop (P := P) n
  filter_upwards [(f.isLocalizingSequence p).tendsto_top,
    ae_all_iff.mpr fun n => Gaussian.localIntegral_agrees_stop W p f (h n) (g n) T,
    ae_all_iff.mpr fun n => Gaussian.localIntegral_agrees_stop W p f (h n) (g n) (min t T)]
    with ω hw ht hu
  obtain ⟨n,hn⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top T))).exists
  have he : integralUpTo W (p.stopField (h n)) (g n) T =
      integralUpTo W (p.stopField (h n)) (g n) (min t T) := by
    unfold integralUpTo
    congr 1
    funext s ω y
    by_cases hs : s ≤ t
    · simp [timeWindow,le_min_iff,hs]
    · simp only [timeWindow,stopField,hz s ω y (lt_of_not_ge hs)]
      split_ifs <;> rfl
  rw [ht n hn.le,hu n ((WithTop.coe_le_coe.mpr (min_le_right t T)).trans hn.le),he]

theorem past_known (p : Tail.Pred F (readField H))
    {hf : ∀ᵐ ω ∂P, Tail.clock 2 0 1 (driver H) ω ≠ ∞}
    (j : Tail.Walsh W e (driver_pred p) hf M) (n : ℕ) (q : Past.Plane) :
    Measurable[F (Past.cutoff n q)] (fun ω => ⟪Past.test n q,M 1 ω⟫_ℝ) := by
  let s := Past.cutoff n q
  let x := Past.test n q
  have hp := Tail.Scalar.test_pred (driver_pred p) 0 1 x
  have hl := Tail.Scalar.test_local hf x
  have hm := stop_at_cut W (t := s) hp hl (fun r ω z hr => by
    simp [Tail.Scalar.test, timeWindow, x, Past.test_after n q hr H, ite_self]) 1
  have he : (fun ω => ⟪x,M 1 ω⟫_ℝ) =ᵐ[P] (fun ω => ⟪x,M (min s 1) ω⟫_ℝ) := by
    filter_upwards [Tail.Scalar.at_time j x 1, Tail.Scalar.at_time j x (min s 1), hm]
      with ω hu hv hw
    exact hu.trans ((congrArg (Real.sqrt 2 * ·) hw).trans hv.symm)
  have h : Measurable[F s] (fun ω => ⟪x,M (min s 1) ω⟫_ℝ) :=
    (show Continuous (fun y : Hilbert => ⟪x,y⟫_ℝ) by fun_prop).measurable.comp
      ((j.1 (min s 1)).mono (F.mono (min_le_left ..)) le_rfl)
  intro A hA
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (h hA)
  filter_upwards [he] with ω hw
  simp only [mem_preimage, show ⟪Past.test n q,M 1 ω⟫_ℝ = ⟪Past.test n q,M (min s 1) ω⟫_ℝ from hw, x]

theorem past_obs (hS : Measurable[F 0] S) (p : Tail.Pred F (readField H))
    {hf : ∀ᵐ ω ∂P, Tail.clock 2 0 1 (driver H) ω ≠ ∞}
    (j : Tail.Walsh W e (driver_pred p) hf M) (n : ℕ) (q : Past.Plane) :
    Measurable[F (Past.cutoff n q)] (fun ω => Past.obs n q ((S + M 1) ω)) := by
  simp only [Past.obs, ← Past.test_eq, Pi.add_apply, inner_add_right]
  have hm : Measurable[F 0] (fun ω => ⟪Past.test n q,S ω⟫_ℝ) :=
    (show Continuous (fun y : Hilbert => ⟪Past.test n q,y⟫_ℝ) by fun_prop).measurable.comp hS
  exact measurable_const.mul ((hm.mono (F.mono bot_le) le_rfl).add (past_known p j n q))

def WStep (W : WhiteNoise P F) (e : HilbertBasis ι ℝ Hilbert)
    (b X : Ω → Field) (M : ℝ≥0 → Ω → Hilbert) : Prop :=
  ∃ (p : Tail.Pred F (readField (linearInput b X)))
    (hf : ∀ᵐ ω ∂P, Tail.clock 2 0 1 (driver (linearInput b X)) ω ≠ ∞),
      Tail.Walsh W e (driver_pred p) hf M

theorem diff_half (hb : Coefficient P (threshold 2 (Tail.gaussConst 1)) b)
    (px : Tail.Pred F (readField X)) (py : Tail.Pred F (readField Y))
    (ix : FiniteWeighted P 2 X) (iy : FiniteWeighted P 2 Y)
    (hm : WStep W e b X M) (hn : WStep W e b Y N) :
    Half P (F 0) (X - Y) (M 1 - N 1) := by
  obtain ⟨p,f,j⟩ := hm
  obtain ⟨q,g,k⟩ := hn
  have hd := finite_sub_pred px py ix iy
  have hf := linear_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb hd
  have hme : ∀ᵐ ω ∂P, Measurable (linearInput b (X-Y) ω) := by
    filter_upwards [hb.meas, hd.meas] with ω h₁ h₂ using h₁.mul h₂
  refine linear_half (by norm_num) le_rfl hb hd ?_
    (((j.1 1).mono (F.le 1) le_rfl).sub ((k.1 1).mono (F.le 1) le_rfl))
  rw [input_sub] at hf hme ⊢
  exact walsh_sub_moment p q j k hme hf

theorem construct_white (e : HilbertBasis ι ℝ Hilbert) (W : WhiteNoise P F)
    (h0 : Measurable[F 0] S) (hs : Integrable S P)
    (hb : Coefficient P (threshold 2 (Tail.gaussConst 1)) b)
    (pb : Tail.Pred F (readField b)) :
    ∃ X M, Tail.Pred F (readField X) ∧ FiniteWeighted P 2 X ∧
      WStep W e b X M ∧ Mild P S M X := by
  refine carrier_fixed hs (WStep W e b) ?_ ?_
    (fun _ _ px py ix iy _ _ hm hn => diff_half hb px py ix iy hm hn)
  · intro X p hx
    obtain ⟨M,j,h⟩ := walsh_half e W (linear_pred pb p) hb hx
    exact ⟨M, ⟨linear_pred pb p, linear_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb hx, j⟩, h.1⟩
  · rintro X _ _ M ⟨p,hf,j⟩
    have h := past_obs h0 p j
    exact ⟨Past.read (S + M 1), Past.read_pred h, ae_of_all _ (Past.read_meas h),
      ae_of_all _ (Past.read_rep (S + M 1))⟩

private theorem cond_of_event {m₀ : MeasurableSpace Ω} (hm : m₀ ≤ m)
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) {C : ℝ}
    (h : ∀ G : Set Ω, MeasurableSet[m₀] G →
      (∫ ω in G, f ω ∂P) ≤ C * ∫ ω in G, g ω ∂P) :
    ∀ᵐ ω ∂P, P[f | m₀] ω ≤ C * P[g | m₀] ω := by
  have h' : P[f | m₀] ≤ᵐ[P.trim hm] P[C • g | m₀] := by
    refine ae_le_of_forall_setIntegral_le
      (Integrable.trim hm integrable_condExp stronglyMeasurable_condExp)
      (Integrable.trim hm integrable_condExp stronglyMeasurable_condExp) ?_
    intro G hG _
    rw [← setIntegral_trim hm stronglyMeasurable_condExp hG,
      ← setIntegral_trim hm stronglyMeasurable_condExp hG,
      setIntegral_condExp hm hf hG, setIntegral_condExp hm (hg.smul C) hG]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    exact h G hG
  filter_upwards [ae_of_ae_trim hm h', condExp_smul (μ := P) C g m₀] with ω hω he
  rw [he] at hω
  exact hω


theorem white_stability (hb : Coefficient P (threshold 2 (Tail.gaussConst 1)) b)
    (px : Tail.Pred F (readField X)) (py : Tail.Pred F (readField Y))
    (ix : FiniteWeighted P 2 X) (iy : FiniteWeighted P 2 Y)
    (hm : WStep W e b X M) (hn : WStep W e b Y N)
    (hx : Mild P S M X) (hy : Mild P T N Y)
    (hs : Measurable[F 0] (S-T)) (hs' : Integrable (S-T) P) :
    ∀ᵐ ω ∂P, P[normAt 2 (X-Y) | F 0] ω ≤ 2 * ‖(S-T) ω‖ := by
  have hd := finite_sub_pred px py ix iy
  have hf := diff_half hb px py ix iy hm hn
  have hu := difference_mild (L := fun t => M t - N t) hx hy EventuallyEq.rfl
  have he : ∀ᵐ ω ∂P, normAt 2 (X-Y) ω ≤ ‖(S-T) ω‖ + ‖(M 1 - N 1) ω‖ := by
    filter_upwards [hu] with ω hw
    have hr : ‖(S-T) ω + (M 1 - N 1) ω‖ = normAt 2 (X-Y) ω := by
      simpa only [toReal_eNorm, normAt, wNorm] using
        congrArg ENNReal.toReal (weighted_two_norm hw)
    rw [← hr]
    exact norm_add_le _ _
  have hc := cond_of_event (F.le 0) hd.integrable hs'.norm (C := 2) (by
    intro G hG
    have hle := integral_mono_ae (μ := P.restrict G) hd.integrable.integrableOn
      (hs'.norm.integrableOn.add hf.1.norm.integrableOn) (ae_restrict_of_ae he)
    change (∫ ω in G, normAt 2 (X-Y) ω ∂P) ≤
      ∫ ω in G, ‖(S-T) ω‖ + ‖(M 1-N 1) ω‖ ∂P at hle
    rw [integral_add hs'.norm.integrableOn hf.1.norm.integrableOn] at hle
    linarith only [hle, hf.2 G hG])
  have hmS : StronglyMeasurable[F 0] (fun ω => ‖(S-T) ω‖) := by
    letI : MeasurableSpace Ω := F 0
    exact hs.norm.stronglyMeasurable
  rw [condExp_of_stronglyMeasurable (F.le 0) hmS hs'.norm] at hc
  exact hc

/-- Only deterministic nonnegative starts in this sign obligation. -/
def DeterministicSign (W : WhiteNoise P F) (e : HilbertBasis ι ℝ Hilbert)
    (b : Ω → Field) : Prop :=
  ∀ (μ : FiniteMeasure ℝ) (Y : Ω → Field) (N : ℝ≥0 → Ω → Hilbert),
    Tail.Pred F (readField Y) → FiniteWeighted P 2 Y → WStep W e b Y N →
    Mild P (start (fun _ => μ)) N Y → Positive P Y

/-- No measurable choice of a solution as a function of its start.
A single countable family of conditional estimates suffices. -/
theorem random_positive
    (hξ : Measurable[F 0] ξ) (iξ : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (hb : Coefficient P (threshold 2 (Tail.gaussConst 1)) b)
    (pb : Tail.Pred F (readField b)) (sgn : DeterministicSign W e b)
    (p : Tail.Pred F (readField X)) (hx : FiniteWeighted P 2 X)
    (hm : WStep W e b X M) (hu : Mild P (start ξ) M X) : Positive P X := by
  let A : Set Hilbert := Set.range (fun μ : FiniteMeasure ℝ => restrictHeat (Conv.init 1 μ))
  letI : Nonempty (↥A) := ⟨⟨restrictHeat (Conv.init 1 0), 0, rfl⟩⟩
  let d : ℕ → ↥A := denseSeq (↥A)
  have ex (n : ℕ) : ∃ Y N, Tail.Pred F (readField Y) ∧ FiniteWeighted P 2 Y ∧
      WStep W e b Y N ∧ Mild P (fun _ => (d n).val) N Y ∧ Positive P Y := by
    obtain ⟨μ,hμ⟩ := (d n).property
    obtain ⟨Y,N,py,iy,hy,uy⟩ :=
      construct_white e W (S := fun _ => (d n).val) measurable_const
        (integrable_const _) hb pb
    refine ⟨Y,N,py,iy,hy,uy,sgn μ Y N py iy hy ?_⟩
    have he : (fun _ : Ω => (d n).val) = start (fun _ => μ) :=
      funext fun _ => hμ.symm
    exact he ▸ uy
  choose Y N py iy hy uy pos using ex
  have hd (n : ℕ) := finite_sub_pred p (py n) hx (iy n)
  have hn : Tail.Pred F (readField (negative X)) :=
    p.comp (f := fun r => max (-r) 0) (by fun_prop)
  have hnegmeas : ∀ᵐ ω ∂P, Measurable (negative X ω) :=
    hx.meas.mono fun _ h => h.neg.max measurable_const
  have he (n : ℕ) : ∀ᵐ ω ∂P, eLpNorm' (weight • negative X ω) 2 slab ≤
      eLpNorm' (weight • (X - Y n) ω) 2 slab := by
    filter_upwards [pos n] with ω h
    refine eLpNorm'_mono_ae (by norm_num) ?_
    filter_upwards [h] with q hq
    change ‖weight q * max (-X ω q) 0‖ ≤ ‖weight q * (X ω q - Y n ω q)‖
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (le_max_right _ _),Real.norm_eq_abs (X ω q - Y n ω q)]
    exact mul_le_mul_of_nonneg_left (max_le (by linarith [neg_le_abs (X ω q - Y n ω q)])
      (abs_nonneg _)) (norm_nonneg _)
  have hl (n : ℕ) : normAt 2 (negative X) ≤ᵐ[P] normAt 2 (X-Y n) := by
    filter_upwards [he n,(hd n).finite] with ω h hi using ENNReal.toReal_mono hi h
  have hnn (ω) : 0 ≤ normAt 2 (negative X) ω := wNorm_nonneg _ _
  have hi : Integrable (normAt 2 (negative X)) P := by
    refine (hd 0).integrable.mono' (weighted_norm_meas hn).aestronglyMeasurable ?_
    filter_upwards [hl 0] with ω hw
    rwa [Real.norm_of_nonneg (hnn ω)]

  have hc (n : ℕ) : ∀ᵐ ω ∂P,
      P[normAt 2 (negative X) | F 0] ω ≤ 2 * dist (start ξ ω) (d n).val := by
    have h := white_stability hb p (py n) hx (iy n) hm (hy n) hu (uy n)
      ((start_meas hξ).sub measurable_const)
      ((start_int (hξ.mono (F.le 0) le_rfl) iξ).sub (integrable_const _))
    filter_upwards [condExp_mono (m := F 0) hi (hd n).integrable (hl n), h] with ω h₁ h₂
    rw [dist_eq_norm]
    exact h₁.trans h₂
  have hc0 : P[normAt 2 (negative X) | F 0] ≤ᵐ[P] 0 := by
    filter_upwards [ae_all_iff.mpr hc] with ω hw
    change P[normAt 2 (negative X) | F 0] ω ≤ (0:ℝ)
    by_contra! hp
    let a : ↥A := ⟨start ξ ω, ξ ω, rfl⟩
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq (↥A)) a _
      (half_pos hp)
    change dist (start ξ ω) (d n).val < P[normAt 2 (negative X) | F 0] ω / 2 at hn
    linarith only [hw n, hn]
  have hz : (∫ ω, normAt 2 (negative X) ω ∂P) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hnn)
    rw [← integral_condExp (F.le 0)]
    exact integral_nonpos_of_ae hc0
  have hz' := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnn) hi).mp hz
  filter_upwards [hz',hnegmeas,he 0,(hd 0).finite] with ω h0 hmeas hle hfin
  have h1 := ne_top_of_le_ne_top hfin hle
  have h2 : eLpNorm' (weight • negative X ω) 2 slab = 0 := by
    change (eLpNorm' (weight • negative X ω) 2 slab).toReal = 0 at h0
    rw [← ENNReal.ofReal_toReal h1,h0,ENNReal.ofReal_zero]
  have h3 := ae_eq_zero_of_eLpNorm'_eq_zero (by norm_num)
    (measurable_weight.smul hmeas).aestronglyMeasurable h2
  filter_upwards [h3,slab_time_ae] with q hq htime
  change weight q * max (-X ω q) 0 = 0 at hq
  have h4 := (mul_eq_zero.mp hq).resolve_left (weight_pos htime.2 q.2).ne'
  exact neg_nonpos.mp ((le_max_left _ _).trans_eq h4)


end Unified.Local20.DC30
end

#check Unified.Local20.DC30.past_known
#print axioms Unified.Local20.DC30.past_known
#check Unified.Local20.DC30.past_obs
#print axioms Unified.Local20.DC30.past_obs
#check Unified.Local20.DC30.diff_half
#print axioms Unified.Local20.DC30.diff_half
#check Unified.Local20.DC30.construct_white
#print axioms Unified.Local20.DC30.construct_white
#check Unified.Local20.DC30.white_stability
#print axioms Unified.Local20.DC30.white_stability
#check Unified.Local20.DC30.random_positive
#print axioms Unified.Local20.DC30.random_positive
