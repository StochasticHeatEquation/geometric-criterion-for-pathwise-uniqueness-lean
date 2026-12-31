import Unified.DotTakeover.Group13AbsorbingBridge
import Unified.MildRestart
import Unified.ConvStable
import Unified.ConvWalsh
import Unified.RegularWhiteStop

/-! Causality of the stopped weighted integral. Test only bounded
operators and scalar reads, and keep the given S in every marked slice. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified Unified.Tail Unified.Stable Unified.Local17.Backward
open scoped NNReal ENNReal InnerProductSpace Unified.Conv
noncomputable section

namespace Group13.Absorbing

def beforeSet (r : ℝ≥0) : Set (ℝ × ℝ) := {p | p.1 ≤ (r:ℝ)}

def truncate (r : ℝ≥0) (f : Conv.Space) : Conv.Space :=
  ((Lp.memLp f).indicator (show MeasurableSet (beforeSet r) from
    measurableSet_le measurable_fst measurable_const).nullMeasurableSet).toLp _

theorem truncate_ae (r : ℝ≥0) (f : Conv.Space) :
    truncate r f =ᵐ[volume] (beforeSet r).indicator (f : ℝ × ℝ → ℝ) :=
  MemLp.coeFn_toLp _

def truncateLinear (r : ℝ≥0) : Conv.Space →ₗ[ℝ] Conv.Space where
  toFun := truncate r
  map_add' f g := by
    apply Lp.ext
    filter_upwards [truncate_ae r (f+g),truncate_ae r f,truncate_ae r g,Lp.coeFn_add f g,
      Lp.coeFn_add (truncate r f) (truncate r g)] with p ha hb hc hd he
    rw [ha,he,Pi.add_apply,hb,hc]
    by_cases hp : p ∈ beforeSet r
    · simp only [indicator_of_mem hp,hd,Pi.add_apply]
    simp only [indicator_of_notMem hp,add_zero]
  map_smul' c f := by
    change truncate r (c • f) = c • truncate r f
    apply Lp.ext
    filter_upwards [truncate_ae r (c • f),truncate_ae r f,Lp.coeFn_smul c f,
      Lp.coeFn_smul c (truncate r f)] with p ha hb hc hd
    rw [ha,hd,Pi.smul_apply,hb]
    by_cases hp : p ∈ beforeSet r
    · simp only [indicator_of_mem hp,hc,Pi.smul_apply]
    simp only [indicator_of_notMem hp,smul_zero]

def truncateOp (r : ℝ≥0) : Conv.Space →L[ℝ] Conv.Space :=
  (truncateLinear r).mkContinuous 1 (by
    intro f
    change ‖truncate r f‖ ≤ 1 * ‖f‖
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [truncate_ae r f] with p hp
    rw [hp,one_mul]
    exact norm_indicator_le_norm_self _ _)

theorem truncate_read (r : ℝ≥0) (f : Conv.Space) :
    truncateOp r f =ᵐ[volume] (beforeSet r).indicator (f : ℝ × ℝ → ℝ) :=
  truncate_ae r f

theorem truncate_zero {r : ℝ≥0} {f : Conv.Space}
    (hf : ∀ᵐ p ∂volume, p ∈ beforeSet r → f p = 0) : truncateOp r f = 0 := by
  apply Lp.ext
  filter_upwards [hf,truncate_read r f,Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × ℝ))]
    with p hp hr hz
  rw [hr,hz]
  by_cases h : p ∈ beforeSet r
  · rw [indicator_of_mem h,hp h]
    rfl
  rw [indicator_of_notMem h]
  rfl

theorem dense_read {f g : Conv.Space} {τ : ℝ≥0}
    (h : ∀ q : ℚ, (q:ℝ).toNNReal ≤ τ →
      truncateOp (q:ℝ).toNNReal f = truncateOp (q:ℝ).toNNReal g) :
    ∀ᵐ p ∂volume, p.1 ∈ Ioc (0:ℝ) (τ:ℝ) → f p = g p := by
  have ha (q : ℚ) : ∀ᵐ p ∂volume, (q:ℝ).toNNReal ≤ τ →
      p ∈ beforeSet (q:ℝ).toNNReal → f p = g p := by
    filter_upwards [truncate_read (q:ℝ).toNNReal f,truncate_read (q:ℝ).toNNReal g]
      with p hp hr hq hh
    rw [h q hq,hr,indicator_of_mem hh,indicator_of_mem hh] at hp
    exact hp.symm
  have hn : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.1 ≠ (τ:ℝ) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    have hz : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ (τ:ℝ) := by
      rw [ae_iff]
      simp
    exact Measure.quasiMeasurePreserving_fst.ae hz
  filter_upwards [ae_all_iff.mpr ha,hn] with p hp hc ht
  obtain ⟨q,hl,hr⟩ := exists_rat_btwn (lt_of_le_of_ne ht.2 hc)
  apply hp q (Real.toNNReal_le_iff_le_coe.mpr hr.le)
  change p.1 ≤ ((q:ℝ).toNNReal : ℝ)
  exact hl.le.trans (Real.le_coe_toNNReal _)

variable {Ω : Type*} {u : Paths.Field Ω} {γ α x : ℝ} {n : ℕ}

def capTime (α γ x : ℝ) (u : Paths.Field Ω) (n : ℕ) :=
  cap α 0 (pole 1 x γ u) n

theorem raw_late {r s : ℝ≥0} (hs : r < s) (w : Ω) (y : ℝ) :
    truncateOp r (weightOp x n (Conv.integrand 1 γ u s w y)) = 0 := by
  apply truncate_zero
  rw [Conv.integrand]
  filter_upwards [weightOp_read x n ((u s w y : ℝ)^γ • Conv.atom 1 s y),
    Lp.coeFn_smul ((u s w y : ℝ)^γ) (Conv.atom 1 s y),Conv.atom_ae 1 s y] with p he hf hg hp
  have hl : ¬ ((s:ℝ) < p.1 ∧ p.1 < ((1:ℝ≥0):ℝ)) :=
    fun h => hs.not_ge (NNReal.coe_le_coe.mp (h.1.le.trans hp))
  rw [he,hf,Pi.smul_apply,hg,ite_eq_right hl,smul_zero,mul_zero]

def rawTest (r : ℝ≥0) (x : ℝ) (n : ℕ) (b : Conv.Space) :=
  (weightOp x n).adjoint ((truncateOp r).adjoint b)

theorem rawTest_zero (b : Conv.Space) {r s : ℝ≥0} (hs : r < s) (w : Ω) (y : ℝ) :
    ⟪rawTest r x n b,Conv.integrand 1 γ u s w y⟫_ℝ = 0 := by
  rw [rawTest,ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,
    raw_late hs,inner_zero_right]

theorem test_stopped (b : Conv.Space) (r s : ℝ≥0) (w : Ω) (y : ℝ) (hs : 0 < s) :
    ⟪(truncateOp r).adjoint b,unitInput α γ x u n s w y⟫_ℝ =
      if s ≤ capTime α γ x u n w then
        ⟪rawTest r x n b,Conv.integrand 1 γ u s w y⟫_ℝ else 0 := by
  simp only [unitInput,stopField,hs,true_and,WithTop.coe_le_coe,capTime,
    rawTest,ContinuousLinearMap.adjoint_inner_left]
  split <;> simp

variable [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {M Y : ℝ≥0 → Ω → Conv.Space} {a : Index} {D : MarkedPRM a P F}
    {S : Set Point} {W : WhiteNoise P F}

theorem capTime_stop (hu : Paths.PredictableField F.predictable u) (α γ x : ℝ) (n : ℕ) :
    IsStoppingTime F (fun w => (capTime α γ x u n w : WithTop ℝ≥0)) :=
  cap_stop (show SheTheorem.PredictableField F (pole 1 x γ u) from pole_pred hu 1 x γ) α 0 n

/-- Equality on each deterministic shorter strip suffices. Use a countable
family of coordinates first, then only rational observation times. -/
theorem before_cap
    (h : ∀ (r : ℝ≥0) (b : Conv.Space), ∀ᵐ w ∂P, r ≤ capTime α γ x u n w →
      ⟪rawTest r x n b,M 1 w⟫_ℝ = ⟪(truncateOp r).adjoint b,Y 1 w⟫_ℝ) :
    ∀ᵐ w ∂P, ∀ᵐ p ∂volume, p.1 ∈ Ioc (0:ℝ) (capTime α γ x u n w : ℝ) →
      heatKernel (1-p.1) (x-p.2) * (M 1 w) p = (Y 1 w) p := by
  have he (q : ℚ) : ∀ᵐ w ∂P, (q:ℝ).toNNReal ≤ capTime α γ x u n w →
      truncateOp (q:ℝ).toNNReal (weightOp x n (M 1 w)) =
        truncateOp (q:ℝ).toNNReal (Y 1 w) := by
    filter_upwards [ae_all_iff.mpr fun i => h (q:ℝ).toNNReal (Conv.basis i)] with w hw ht
    apply Conv.basis.repr.injective
    ext i
    have hi := hw i ht
    rw [rawTest,ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left] at hi
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,hi]
  filter_upwards [ae_all_iff.mpr he] with w hw
  filter_upwards [dense_read hw, weightOp_read x n (M 1 w)] with p hp hm ht
  have hl := ht.2.trans (NNReal.coe_le_coe.mpr (cap_le α 0 (pole 1 x γ u) n w))
  have eq := hp ht
  rw [hm,poleWeight,ite_eq_left hl] at eq
  exact eq

/- On Gaussian test fields supported up to r, a terminal read is already
the read at min r 1. This is the local calculation of the private end_min
in Unified.LipWhite, with no stochastic integration machinery added. -/
section White
variable {H J : ℝ≥0 → Ω → ℝ → ℝ} {t : ℝ≥0}
private theorem white_end_min (W : WhiteNoise P F) (p : PredictableField F H) (f : LocallySquareIntegrable P H)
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


theorem white_test_before {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0)))
    (p : SheTheorem.PredictableField F H) (f : LocallySquareIntegrable P H)
    (q : SheTheorem.PredictableField F J) (g : LocallySquareIntegrable P J)
    (he : J = stopField (fun w => (τ w : WithTop ℝ≥0)) H)
    (hz : ∀ s w y, t < s → H s w y = 0) :
    ∀ᵐ w ∂P, t ≤ τ w → localIntegral W p f 1 w = localIntegral W q g 1 w := by
  subst J
  have hz' : ∀ s w y, t < s → stopField (fun w => (τ w : WithTop ℝ≥0)) H s w y = 0 := by
    intro s w y hs
    simp [stopField,hz s w y hs] <;> exact ite_self 0
  filter_upwards [white_end_min W p f hz 1,white_end_min W q g hz' 1,
    Unified.Regular.white_stop W p f (min t 1) hτ] with w hp hq hw ht
  rw [hp,hq]
  exact hw (WithTop.coe_le_coe.mpr ((min_le_left ..).trans ht))

theorem white_before_cap (hu : Paths.PredictableField F.predictable u)
    {hf : ∀ᵐ w ∂P, clock 2 0 1 (Conv.integrand 1 γ u) w ≠ ∞}
    (j : Walsh W Conv.basis (Conv.integrand_pred hu 1 γ) hf M)
    (jy : Walsh W Conv.basis (unitInput_pred hu 2 γ x n)
      (ae_of_all P (unitInput_finite (by norm_num) γ x u n)) Y) :
    ∀ᵐ w ∂P, ∀ᵐ p ∂volume, p.1 ∈ Ioc (0:ℝ) (capTime 2 γ x u n w : ℝ) →
      heatKernel (1-p.1) (x-p.2) * (M 1 w) p = (Y 1 w) p := by
  apply before_cap
  intro r b
  obtain ⟨p,f,hp⟩ := j.scalarize (rawTest r x n b)
  obtain ⟨q,g,hq⟩ := jy.scalarize ((truncateOp r).adjoint b)
  have he := white_test_before (W := W) (t := r) (capTime_stop hu 2 γ x n) p f q g
    (by
      funext s w y
      by_cases hs : s ∈ Ioc (0:ℝ≥0) 1
      · simp only [Tail.window,ite_eq_left hs,test_stopped b r s w y hs.1,
          stopField,hs.1,true_and,WithTop.coe_le_coe]
      simp [Tail.window,hs,stopField] <;> exact (ite_self 0).symm)
    (by
      intro s w y hs
      simp only [Tail.window]
      split
      · exact rawTest_zero b hs w y
      · exact inner_zero_right _)
  filter_upwards [he,hp,hq] with w hw ho hn ht
  rw [ho 1,hn 1,hw ht]

end White

theorem jump_before_cap (hu : Paths.PredictableField F.predictable u)
    (hf : ∀ᵐ w ∂P, clock a.val 0 1 (Conv.integrand 1 γ u) w ≠ ∞)
    (hS : MeasurableSet S)
    (j : Jump Conv.basis D (Conv.integrand 1 γ u) 0 1 S M)
    (jy : Jump Conv.basis D (unitInput a.val γ x u n) 0 1 S Y) :
    ∀ᵐ w ∂P, ∀ᵐ p ∂volume, p.1 ∈ Ioc (0:ℝ) (capTime a.val γ x u n w : ℝ) →
      heatKernel (1-p.1) (x-p.2) * (M 1 w) p = (Y 1 w) p := by
  apply before_cap
  intro r b
  let τ := capTime a.val γ x u n
  let G := markedSlice (fun w s y => ⟪rawTest r x n b,Conv.integrand 1 γ u s w y⟫_ℝ)
    0 1 S
  have hi := j.scalarize (Conv.integrand_pred hu 1 γ) hS hf (rawTest r x n b)
  change Compensated D G (fun t w => ⟪rawTest r x n b,M t w⟫_ℝ) at hi
  have hj := jy.scalarize (unitInput_pred hu a.val γ x n) hS
    (ae_of_all P (unitInput_finite (zero_lt_one.trans a.property.1) γ x u n))
    ((truncateOp r).adjoint b)
  have he : G - (later τ).indicator G =
      markedSlice (fun w s y => ⟪(truncateOp r).adjoint b,unitInput a.val γ x u n s w y⟫_ℝ)
        0 1 S := by
    funext z
    rw [Pi.sub_apply]
    by_cases hs : z.2 ∈ S ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) 1
    · have hp : 0 < z.2.1 := hs.2.1
      by_cases hn : z.2.1 ≤ capTime a.val γ x u n z.1
      · have hc : z ∉ later τ := not_lt.mpr hn
        simp only [indicator_of_notMem hc,sub_zero,G,markedSlice,indicator_of_mem hs,
          test_stopped b r z.2.1 z.1 z.2.2.1 hp,ite_eq_left hn]
      · have hc : z ∈ later τ := lt_of_not_ge hn
        simp only [indicator_of_mem hc,sub_self,markedSlice,indicator_of_mem hs,
          test_stopped b r z.2.1 z.1 z.2.2.1 hp,ite_eq_right hn,zero_mul]
    · by_cases hc : z ∈ later τ <;> simp [hc,G,markedSlice,hs]
  have hz : (futureSet r univ).indicator G = 0 := by
    funext z
    by_cases hs : z ∈ futureSet r univ
    · rw [indicator_of_mem hs]
      simp only [G,markedSlice,indicator,rawTest_zero b hs.1,zero_mul,ite_self,Pi.zero_apply]
    exact indicator_of_notMem hs _
  have hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0)) := capTime_stop hu a.val γ x n
  have hs := hi.sub (hi.after_stop hτ)
  have hr := hi.after r
  rw [he] at hs
  rw [hz] at hr
  filter_upwards [hs.unique hj,hr.unique (Compensated.zero D)] with w hw hv ht
  have h1 : ⟪rawTest r x n b,M 1 w⟫_ℝ = ⟪rawTest r x n b,M (min r 1) w⟫_ℝ :=
    sub_eq_zero.mp (hv 1)
  have h2 := sub_eq_zero.mp (hv (min (τ w) 1))
  rw [← min_assoc,min_eq_left ht] at h2
  have hd : ⟪rawTest r x n b,M (min (τ w) 1) w⟫_ℝ =
      ⟪(truncateOp r).adjoint b,Y 1 w⟫_ℝ := by
    simpa only [Pi.sub_apply,sub_sub_cancel] using hw 1
  exact h1.trans (h2.symm.trans hd)

end Group13.Absorbing

#check Group13.Absorbing.before_cap
#check Group13.Absorbing.white_before_cap
#check Group13.Absorbing.jump_before_cap
#print axioms Group13.Absorbing.dense_read
#print axioms Group13.Absorbing.white_before_cap
#print axioms Group13.Absorbing.jump_before_cap
