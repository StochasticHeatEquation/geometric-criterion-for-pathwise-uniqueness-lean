import Orthogonal06
import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import Unified.BridgeRestart

/-! Products of two nonnegative stochastic integrals on a closed interval. -/
set_option maxHeartbeats 550000

-- Common localization and the extended conditional expectation

open MeasureTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
namespace Group06.Disjoint

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {s v : ℝ≥0} {M N X Y : ℝ≥0 → Ω → ℝ}

def interval (F : Filtration ℝ≥0 m) (s v : ℝ≥0) : Filtration (Icc s v) m where
  seq t := F t.val
  mono' _ _ h := F.mono h
  le' t := F.le t.val

/-- Localization on the closed interval. The increasing stops eventually
reach the right endpoint, including any terminal jump. -/
def LocalOn (P : Measure Ω) (F : Filtration ℝ≥0 m) (s v : ℝ≥0)
    (Z : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ τ : ℕ → Ω → WithTop ℝ≥0, Monotone τ ∧
    (∀ n, IsStoppingTime F (τ n)) ∧ (∀ n ω, (s : WithTop ℝ≥0) ≤ τ n ω) ∧
    (∀ᵐ ω ∂P, ∀ᶠ n in atTop, (v : WithTop ℝ≥0) ≤ τ n ω) ∧
    ∀ n, Martingale (fun t : Icc s v => stoppedProcess Z (τ n) t.val) (interval F s v) P

def ProductResult (P : Measure Ω) (F : Filtration ℝ≥0 m) (s v : ℝ≥0)
    (X Y : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂P, ∀ t ∈ Icc s v, 0 ≤ X t ω * Y t ω) ∧
  (Integrable (X s * Y s) P → LocalOn P F s v (X * Y)) ∧
  (condLExp (F s) P (fun ω => ENNReal.ofReal (X v ω * Y v ω)) ≤ᵐ[P]
    fun ω => ENNReal.ofReal (X s ω * Y s ω))

theorem shifted (h : SquarePair P F s v M N)
    {a b : Ω → ℝ} (ha : Measurable[F s] a) (hb : Measurable[F s] b)
    (ia : MemLp a 2 P) (ib : MemLp b 2 P) {r t : ℝ≥0}
    (hsr : s ≤ r) (hrt : r ≤ t) (htv : t ≤ v) :
    P[(M t + a) * (N t + b) | F r] =ᵐ[P] (M r + a) * (N r + b) := by
  have a' := (ha.mono (F.mono hsr) le_rfl).stronglyMeasurable
  have b' := (hb.mono (F.mono hsr) le_rfl).stronglyMeasurable
  have hi := (h.lp t).integrable_mul (h.rp t)
  have hj := ia.integrable_mul (h.rp t)
  have hk := ((h.lp t).add ia).integrable_mul ib
  rw [mul_add,add_mul]
  have he := condExp_add (f:=M t) (g:=a) (h.lm.integrable t)
    (ia.integrable (by norm_num)) (F r)
  rw [condExp_of_stronglyMeasurable (F.le r) a' (ia.integrable (by norm_num))] at he
  filter_upwards [condExp_add (hi.add hj) hk (F r),condExp_add hi hj (F r),
    h.cross r t hsr hrt htv,condExp_mul_of_stronglyMeasurable_left a' hj (h.rm.integrable t),
    condExp_mul_of_stronglyMeasurable_right b' hk
      ((h.lm.integrable t).add (ia.integrable (by norm_num))),he,h.lm.2 hrt,h.rm.2 hrt]
    with ω h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1,Pi.add_apply,h2,Pi.add_apply,h3,h4,h5,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,
    h6,Pi.add_apply,h7,h8]
  simp only [Pi.mul_apply,Pi.add_apply]
  ring

private theorem terminal {Z : ℕ → Ω → ℝ} {U W : Ω → ℝ} (hu : Measurable[F s] U)
    (hi : ∀ n, Integrable (Z n) P) (hn : ∀ n, 0 ≤ᵐ[P] Z n)
    (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, Z n ω = W ω)
    (hb : ∀ n, ∀ A, MeasurableSet[F s] A →
      ENNReal.ofReal (∫ ω in A, Z n ω ∂P) ≤ ∫⁻ ω in A, ENNReal.ofReal (U ω) ∂P) :
    condLExp (F s) P (fun ω => ENNReal.ofReal (W ω)) ≤ᵐ[P] fun ω => ENNReal.ofReal (U ω) := by
  apply ae_le_of_ae_le_trim (hm:=F.le s)
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ:=P.trim (F.le s))
    (measurable_condLExp _ _ _)
  intro A hA _
  rw [setLIntegral_condLExp_trim (F.le s) _ _ hA,setLIntegral_trim (F.le s) hu.ennreal_ofReal hA]
  let f := fun n ω => ENNReal.ofReal (Z n ω)
  have hlim : (fun ω => ENNReal.ofReal (W ω)) =ᵐ[P.restrict A]
      fun ω => liminf (fun n => f n ω) atTop := by
    filter_upwards [ae_restrict_of_ae he] with ω hw
    exact (tendsto_const_nhds.congr' (show (fun _ => ENNReal.ofReal (W ω)) =ᶠ[atTop]
      fun n => f n ω from hw.mono fun _ h => congrArg ENNReal.ofReal h.symm)).liminf_eq.symm
  rw [lintegral_congr_ae hlim]
  refine (lintegral_liminf_le' (f:=f)
    (fun n => (hi n).aemeasurable.ennreal_ofReal.restrict)).trans ?_
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  filter_upwards with n
  simpa only [f,← ofReal_integral_eq_lintegral_ofReal (hi n).integrableOn
    (ae_restrict_of_ae (hn n))] using hb n A hA


variable [F.IsComplete P]

omit [IsProbabilityMeasure P] in
theorem mart_of_eq {Z V : ℝ≥0 → Ω → ℝ}
    (he : ∀ t ∈ Icc s v, Z t =ᵐ[P] V t)
    (hm : ∀ t ∈ Icc s v, Measurable[F t] (V t))
    (hc : ∀ r t, s ≤ r → r ≤ t → t ≤ v → P[V t | F r] =ᵐ[P] V r) :
    Martingale (fun t : Icc s v => Z t.val) (interval F s v) P := by
  constructor
  · intro t
    apply Measurable.stronglyMeasurable
    intro A hA
    apply Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) (hm t t.property hA)
    filter_upwards [he t t.property] with ω h
    exact show Z t ω ∈ A ↔ V t ω ∈ A by rw [h]
  · intro r t h
    exact (condExp_congr_ae (he t t.property)).trans
      ((hc r t r.property.1 h t.property.2).trans (he r r.property).symm)

theorem mask_martingale {τ : Ω → WithTop ℝ≥0}
    (h : SquarePair P F s v M N)
    (hx : Measurable[F s] (X s)) (hy : Measurable[F s] (Y s))
    (he : ∀ t ∈ Icc s v, ∀ᵐ ω ∂P,
      stoppedProcess X τ t ω = X s ω + (M t ω - M s ω) ∧
      stoppedProcess Y τ t ω = Y s ω + (N t ω - N s ω))
    {B : Set Ω} (hb : MeasurableSet[F s] B) (C : ℝ)
    (hbnd : ∀ ω ∈ B, ‖X s ω‖ ≤ C ∧ ‖Y s ω‖ ≤ C) (hc : 0 ≤ C) :
    Martingale (fun t : Icc s v => B.indicator (stoppedProcess (X * Y) τ t.val))
      (interval F s v) P := by
  let a := B.indicator (X s) - M s
  let b := B.indicator (Y s) - N s
  have ma : Measurable[F s] a := (hx.indicator hb).sub (h.lm.1 s).measurable
  have mb : Measurable[F s] b := (hy.indicator hb).sub (h.rm.1 s).measurable
  have ia : MemLp a 2 P := by
    refine MemLp.sub (MemLp.of_bound
      (((hx.indicator hb).mono (F.le s) le_rfl).aestronglyMeasurable) C ?_) (h.lp s)
    filter_upwards with ω
    by_cases hw : ω ∈ B
    · rw [indicator_of_mem hw]; exact (hbnd ω hw).1
    · rw [indicator_of_notMem hw,norm_zero]; exact hc
  have ib : MemLp b 2 P := by
    refine MemLp.sub (MemLp.of_bound
      (((hy.indicator hb).mono (F.le s) le_rfl).aestronglyMeasurable) C ?_) (h.rp s)
    filter_upwards with ω
    by_cases hw : ω ∈ B
    · rw [indicator_of_mem hw]; exact (hbnd ω hw).2
    · rw [indicator_of_notMem hw,norm_zero]; exact hc
  let V := fun t => B.indicator ((M t + a) * (N t + b))
  refine mart_of_eq (Z:=fun t => B.indicator (stoppedProcess (X * Y) τ t))
    (V:=V) ?_ ?_ ?_
  · intro t ht
    filter_upwards [he t ht] with ω hω
    by_cases hw : ω ∈ B
    · simp only [V,indicator_of_mem hw]
      change stoppedProcess X τ t ω * stoppedProcess Y τ t ω = _
      rw [hω.1,hω.2]
      simp only [a,b,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,indicator_of_mem hw]
      ring
    · simp [V,hw]
  · intro t ht
    have l := F.mono ht.1
    exact ((((h.lm.1 t).measurable.add (ma.mono l le_rfl)).mul
      ((h.rm.1 t).measurable.add (mb.mono l le_rfl))).indicator (l _ hb))
  · intro r t hsr hrt htv
    exact (condExp_indicator (((h.lp t).add ia).integrable_mul ((h.rp t).add ib))
      (F.mono hsr _ hb)).trans (shifted h ma mb ia ib hsr hrt htv).indicator

omit [F.IsComplete P] in
theorem from_masks {Z : ℝ≥0 → Ω → ℝ} (hsv : s ≤ v)
    (hz : Measurable[F s] (Z s)) (hn : ∀ᵐ ω ∂P, ∀ t ∈ Icc s v, 0 ≤ Z t ω)
    {τ : ℕ → Ω → WithTop ℝ≥0} (ht : ∀ n, IsStoppingTime F (τ n))
    (hmono : Monotone τ) (hstart : ∀ n ω, (s : WithTop ℝ≥0) ≤ τ n ω)
    (hend : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (v : WithTop ℝ≥0) ≤ τ n ω)
    {B : ℕ → Set Ω} (hb : ∀ n, MeasurableSet[F s] (B n)) (hbm : Monotone B)
    (hbe : ∀ ω, ∀ᶠ n in atTop, ω ∈ B n)
    (hm : ∀ n, Martingale (fun t : Icc s v => (B n).indicator (stoppedProcess Z (τ n) t.val))
      (interval F s v) P) :
    (Integrable (Z s) P → LocalOn P F s v Z) ∧
    (condLExp (F s) P (fun ω => ENNReal.ofReal (Z v ω)) ≤ᵐ[P]
      fun ω => ENNReal.ofReal (Z s ω)) := by
  classical
  let l : Icc s v := ⟨s,le_rfl,hsv⟩
  let r : Icc s v := ⟨v,hsv,le_rfl⟩
  constructor
  · intro hi
    let ρ := fun n => (B n).piecewise (τ n) (fun _ => (s : WithTop ℝ≥0))
    refine ⟨ρ,?_,fun n => (ht n).piecewise_of_le (isStoppingTime_const F s)
      (hstart n) (fun _ => le_rfl) (hb n),?_,?_,?_⟩
    · intro i j hij ω
      by_cases h : ω ∈ B i
      · simpa only [ρ,piecewise,h,hbm hij h,ite_true] using hmono hij ω
      · by_cases k : ω ∈ B j
        · simp only [ρ,piecewise,h,k,ite_false,ite_true]
          exact hstart j ω
        · simp only [ρ,piecewise,h,k,ite_false]
          exact le_rfl
    · intro n ω
      by_cases h : ω ∈ B n
      · simp only [ρ,piecewise,h,ite_true]
        exact hstart n ω
      · simp only [ρ,piecewise,h,ite_false]
        exact le_rfl
    · filter_upwards [hend] with ω hw
      filter_upwards [hbe ω,hw] with n he he'
      simpa [ρ,piecewise,he] using he'
    intro n
    let c := (B n)ᶜ.indicator (Z s)
    have ic : Integrable c P := hi.indicator (F.le s _ (hb n).compl)
    have mc (t : Icc s v) : Measurable[F t.val] c :=
      (hz.indicator (hb n).compl).mono (F.mono t.property.1) le_rfl
    have hc : Martingale (fun _ : Icc s v => c) (interval F s v) P := by
      refine ⟨fun t => (mc t).stronglyMeasurable,?_⟩
      intro t u _
      exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (F.le t.val)
        (mc t).stronglyMeasurable ic)
    have eq : (fun t : Icc s v => stoppedProcess Z (ρ n) t.val) =
        (fun t : Icc s v => (B n).indicator (stoppedProcess Z (τ n) t.val)) +
          (fun _ : Icc s v => c) := by
      funext t ω
      by_cases h : ω ∈ B n
      · simp [ρ,c,piecewise,stoppedProcess,h]
      · have hh : (s : WithTop ℝ≥0) ≤ (t.val : WithTop ℝ≥0) :=
          WithTop.coe_le_coe.mpr t.property.1
        simp [ρ,c,piecewise,stoppedProcess,h]
        exact congrArg (fun q : WithTop ℝ≥0 => Z q.untopA ω) (min_eq_right hh)
    rw [eq]
    exact (hm n).add hc
  · let U := fun n => (B n).indicator (stoppedProcess Z (τ n) v)
    have hp (n) : 0 ≤ᵐ[P] U n := by
      filter_upwards [hn] with ω hw
      by_cases h : ω ∈ B n
      · unfold U
        rw [Pi.zero_apply,indicator_of_mem h]
        let q := min (v : WithTop ℝ≥0) (τ n ω)
        have hq : q ≠ ⊤ := ((min_le_left ..).trans_lt (WithTop.coe_lt_top v)).ne
        apply hw
        change q.untopA ∈ Icc s v
        have hl : (s : WithTop ℝ≥0) ≤ q := le_min (WithTop.coe_le_coe.mpr hsv) (hstart n ω)
        have hu : q ≤ (v : WithTop ℝ≥0) := min_le_left ..
        exact ⟨(WithTop.le_untopA_iff hq).mpr hl,(WithTop.untopA_le_iff hq).mpr hu⟩
      · simp [U,h]
    refine terminal (Z:=U) hz (fun n => (hm n).integrable r) hp ?_ ?_
    · filter_upwards [hend] with ω hw
      filter_upwards [hbe ω,hw] with n he he'
      exact (indicator_of_mem he _).trans (stoppedProcess_eq_of_le he')
    intro n A hA
    have e := (hm n).setIntegral_eq (i:=l) (j:=r) (show l ≤ r from hsv) hA
    have hl : stoppedProcess Z (τ n) s = Z s := funext fun ω => stoppedProcess_eq_of_le (hstart n ω)
    change (∫ ω in A, (B n).indicator (stoppedProcess Z (τ n) s) ω ∂P) =
      ∫ ω in A, U n ω ∂P at e
    have il := (hm n).integrable l
    change Integrable ((B n).indicator (stoppedProcess Z (τ n) s)) P at il
    rw [hl] at e il
    have hl' : 0 ≤ᵐ[P] (B n).indicator (Z s) := by
      filter_upwards [hn] with ω hw
      by_cases h : ω ∈ B n <;> simp [h,hw s ⟨le_rfl,hsv⟩]
    rw [← e,ofReal_integral_eq_lintegral_ofReal il.integrableOn (ae_restrict_of_ae hl')]
    exact lintegral_mono fun ω => by by_cases h : ω ∈ B n <;> simp [h]

theorem result_of_square_pairs (hsv : s ≤ v)
    (hx : Measurable[F s] (X s)) (hy : Measurable[F s] (Y s))
    (hn : ∀ᵐ ω ∂P, ∀ t ∈ Icc s v, 0 ≤ X t ω * Y t ω)
    {σ : ℕ → Ω → WithTop ℝ≥0} (ht : ∀ n, IsStoppingTime F (σ n))
    (hmono : Monotone σ)
    (hend : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (v : WithTop ℝ≥0) ≤ σ n ω)
    (hpair : ∀ n, ∃ M N, SquarePair P F s v M N ∧
      ∀ t ∈ Icc s v, ∀ᵐ ω ∂P,
        stoppedProcess X (fun z => max (σ n z) ↑s) t ω = X s ω + (M t ω - M s ω) ∧
        stoppedProcess Y (fun z => max (σ n z) ↑s) t ω = Y s ω + (N t ω - N s ω)) :
    ProductResult P F s v X Y := by
  let B := fun n : ℕ => {ω | ‖X s ω‖ ≤ (n:ℝ) ∧ ‖Y s ω‖ ≤ (n:ℝ)}
  have hb (n) : MeasurableSet[F s] (B n) := by
    let : MeasurableSpace Ω := F s
    exact (measurableSet_le hx.norm measurable_const).inter (measurableSet_le hy.norm measurable_const)
  refine ⟨hn,from_masks (Z:=X * Y) hsv (hx.mul hy) hn
    (τ := fun n z => max (σ n z) ↑s) (fun n => (ht n).max_const s) ?_ ?_ ?_ hb ?_ ?_ ?_⟩
  · intro i j hij ω
    exact max_le_max (hmono hij ω) le_rfl
  · intro n ω
    exact le_max_right .. 
  · filter_upwards [hend] with ω hw
    exact hw.mono fun _ h => h.trans (le_max_left ..)
  · intro i j hij ω hw
    exact ⟨hw.1.trans (Nat.cast_le.mpr hij),hw.2.trans (Nat.cast_le.mpr hij)⟩
  · intro ω
    obtain ⟨n,hn'⟩ := exists_nat_gt (max ‖X s ω‖ ‖Y s ω‖)
    filter_upwards [eventually_ge_atTop n] with k hk
    exact max_le_iff.mp (hn'.le.trans (Nat.cast_le.mpr hk))
  · intro n
    obtain ⟨M,N,h,h'⟩ := hpair n
    exact mask_martingale h hx hy h' (hb n) n (fun _ hw => hw) (by positivity)

end Group06.Disjoint
#print axioms Group06.Disjoint.result_of_square_pairs
end

-- Walsh integrals

open MeasureTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Group06.Disjoint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {s v : ℝ≥0}
    {X Y I M : ℝ≥0 → Ω → ℝ} {H K : ℝ≥0 → Ω → ℝ → ℝ}

omit [IsProbabilityMeasure P] in
/-- If the auxiliary stop has already passed at the start, the actual
process is stopped immediately and both stopped integral increments vanish. -/
theorem restart_stopped {σ : Ω → WithTop ℝ≥0}
    (he : ∀ᵐ ω ∂P, ∀ t ∈ Icc s v, X t ω = X s ω + (I t ω - I s ω))
    (hm : ∀ t, stoppedProcess I σ t =ᵐ[P] M t) (t : ℝ≥0) (ht : t ∈ Icc s v) :
    ∀ᵐ ω ∂P, stoppedProcess X (fun z => max (σ z) ↑s) t ω =
      X s ω + (M t ω - M s ω) := by
  filter_upwards [he,hm t,hm s] with ω h h1 h2
  rw [← h1,← h2]
  have hs := WithTop.coe_le_coe.mpr ht.1
  rcases le_total (s : WithTop ℝ≥0) (σ ω) with l | l
  · rw [stoppedProcess_eq_of_le l]
    simp only [stoppedProcess,max_eq_left l]
    apply h
    let q := min (t : WithTop ℝ≥0) (σ ω)
    have hq : q ≠ ⊤ := ((min_le_left ..).trans_lt (WithTop.coe_lt_top t)).ne
    have hl : (s : WithTop ℝ≥0) ≤ q := le_min hs l
    have hu : q ≤ (v : WithTop ℝ≥0) := (min_le_left ..).trans (WithTop.coe_le_coe.mpr ht.2)
    change q.untopA ∈ Icc s v
    exact ⟨(WithTop.le_untopA_iff hq).mpr hl,(WithTop.untopA_le_iff hq).mpr hu⟩
  · rw [stoppedProcess_eq_of_ge (l.trans hs),stoppedProcess_eq_of_ge l,sub_self,add_zero]
    simp only [stoppedProcess,max_eq_right l,min_eq_right hs]
    rfl

private theorem on_stop (W : WhiteNoise P F)
    (p : PredictableField F H) (h : LocallySquareIntegrable P H)
    (n : ℕ) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime F σ)
    (hle : σ ≤ energyStop H n) (t : ℝ≥0) :
    stoppedProcess (localIntegral W p h) σ t =ᵐ[P]
      integralProcess W ((p.stopField (p.isStoppingTime_energyStop n)).stopField hσ)
        (stopField_memLp hσ (p.memLp_energyStop (P:=P) n)) t := by
  have hc := (localIntegral_spec W p h).1
  have hs := integralUpTo_stopped_ae W (p.stopField (p.isStoppingTime_energyStop n))
    (p.memLp_energyStop n) hσ (hc.2 n) (continuous_stopped_path _ hc.1) t
  rw [stoppedProcess_stoppedProcess_of_le_right hle] at hs
  exact hs.symm.trans (integralProcess_ae W _ _ t)

/-- Same white noise and filtration, no moment bound on either initial
value. Disjointness is needed only on the indicated time window. -/
theorem disjoint_walsh_product (W : WhiteNoise P F) (hsv : s ≤ v)
    (hp : PredictableField F H) (hq : PredictableField F K)
    (hi : LocallySquareIntegrable P H) (hj : LocallySquareIntegrable P K)
    (hd : ∀ᵐ z ∂(volume : Measure ℝ).prod (P.prod (volume : Measure ℝ)),
      z.1.toNNReal ∈ Ioc s v → zeroExtendField H z * zeroExtendField K z = 0)
    (hx : Measurable[F s] (X s)) (hy : Measurable[F s] (Y s))
    (hn : ∀ᵐ ω ∂P, ∀ t ∈ Icc s v, 0 ≤ X t ω ∧ 0 ≤ Y t ω)
    (ex : ∀ᵐ ω ∂P, ∀ t ∈ Icc s v, X t ω = X s ω +
      (localIntegral W hp hi t ω - localIntegral W hp hi s ω))
    (ey : ∀ᵐ ω ∂P, ∀ t ∈ Icc s v, Y t ω = Y s ω +
      (localIntegral W hq hj t ω - localIntegral W hq hj s ω)) :
    ProductResult P F s v X Y := by
  let σ := fun n => energyStop H n ⊓ energyStop K n
  have hσ (n) : IsStoppingTime F (σ n) :=
    (hp.isStoppingTime_energyStop n).min (hq.isStoppingTime_energyStop n)
  refine result_of_square_pairs hsv hx hy
    (hn.mono fun _ h t ht => mul_nonneg (h t ht).1 (h t ht).2) hσ
    (fun _ _ h => inf_le_inf (energyStop_mono H h) (energyStop_mono K h)) ?_ ?_
  · filter_upwards [(hi.isLocalizingSequence hp).tendsto_top,
      (hj.isLocalizingSequence hq).tendsto_top] with ω hu hw
    filter_upwards [hu.eventually (lt_mem_nhds (WithTop.coe_lt_top v)),
      hw.eventually (lt_mem_nhds (WithTop.coe_lt_top v))] with n h k
    exact le_min h.le k.le
  intro n
  have hm := on_stop W hp hi n (hσ n) inf_le_left
  have hk := on_stop W hq hj n (hσ n) inf_le_right
  refine ⟨_,_,walsh_pair W _ _ _ _ ?_,fun t ht =>
    (restart_stopped ex hm t ht).and (restart_stopped ey hk t ht)⟩
  filter_upwards [hd] with z h htime
  specialize h htime
  simp only [zeroExtendField,stopField] at h ⊢
  split_ifs at * <;> first | exact h | simp

end Group06.Disjoint
#print axioms Group06.Disjoint.disjoint_walsh_product
end

-- Stopping the marked integral at a closed endpoint

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Group06.Disjoint

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {s v : ℝ≥0} {a : Index} {D : MarkedPRM a P F}
  {f g : Ω × Point → ℝ} {X Y I J : ℝ≥0 → Ω → ℝ}

omit m in
private theorem truncate_section (f : Ω × Point → ℝ) (τ : Ω → ℝ≥0)
    (hf : ∀ ω (p : Point), p.1 = (0:ℝ≥0) → f (ω,p) = 0) (ω : Ω) (t : ℝ≥0) (N : Measure Point) :
    (∫ p in {q : Point | q.1 ≤ t}, stopped (fun z => ↑(τ z)) f (ω,p) ∂N) =
      ∫ p in {q : Point | q.1 ≤ min t (τ ω)}, f (ω,p) ∂N := by
  have he : (fun p => stopped (fun z => ↑(τ z)) f (ω,p)) =
      {q : Point | q.1 ≤ τ ω}.indicator (fun p => f (ω,p)) := by
    funext p
    by_cases hp : p.1 = 0
    · unfold stopped
      trans 0
      · apply Set.indicator_apply_eq_zero.mpr
        exact fun _ => hf ω p hp
      · symm
        apply Set.indicator_apply_eq_zero.mpr
        exact fun _ => hf ω p hp
    have hpos : 0 < p.1 := lt_of_le_of_ne bot_le (Ne.symm hp)
    simp only [stopped,indicator,untilSet,mem_ofPred_eq,hpos,true_and,WithTop.coe_le_coe]
  have hm : MeasurableSet {q : Point | q.1 ≤ τ ω} := measurableSet_le measurable_fst measurable_const
  rw [he,integral_indicator hm,Measure.restrict_restrict hm]
  congr 2
  ext q
  simp [le_min_iff,and_comm]

/-- The actual UCP definition commutes with a closed, random endpoint.
No integrability of a second moment is used in this step. -/
theorem stop_integral (h : MarkedPredictable F f)
    (hi : Unified.Stable.IsIntegral D (fun ω p => f (ω,p)) I)
    (h0 : ∀ ω (p : Point), p.1 = 0 → f (ω,p) = 0) (τ : Ω → ℝ≥0) :
    Unified.Stable.IsIntegral D (fun ω p => stopped (fun z => ↑(τ z)) f (ω,p))
      (stoppedProcess I (fun z => ↑(τ z))) := by
  let u := trunc (exhaustion a) Nat.cast f
  have hz (n : ℕ) (ω : Ω) (p : Point) (hp : p.1 = 0) : u n (ω,p) = 0 :=
    abs_nonpos_iff.mp (by simpa only [h0 ω p hp,abs_zero] using (canonical h a).dom n (ω,p))
  have he (n : ℕ) : trunc (exhaustion a) Nat.cast (stopped (fun z => ↑(τ z)) f) n =
      stopped (fun z => ↑(τ z)) (u n) := by
    funext z
    rcases z with ⟨ω,p⟩
    simp only [u,trunc,stopped,indicator]
    split_ifs <;> simp
  apply (D.canonical_iff (stopped (fun z => ↑(τ z)) f) _).mp
  intro T ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((D.canonical_iff f I).mpr hi T ε hε) (fun _ => bot_le) ?_
  intro n
  simp only [he]
  apply measure_mono
  rintro ω ⟨t,ht,hlt⟩
  refine ⟨min t (τ ω),(min_le_left ..).trans ht,?_⟩
  unfold MarkedPRM.value raw at hlt
  rw [truncate_section (u n) τ (hz n),truncate_section (u n) τ (hz n)] at hlt
  exact hlt

open Localization

omit m in
theorem mono_crossing (a : Index) (g : Ω × Point → ℝ) :
    Monotone (crossing a g) := by
  intro n k hnk ω
  have hl : crossing a g n ω ≤ (n : ℝ≥0) :=
    csInf_le (OrderBot.bddBelow _) (Or.inl rfl)
  refine le_csInf (show {t : ℝ≥0 | t = k ∨ (k : ℝ≥0∞) < energy a g ω t}.Nonempty
    from ⟨k,Or.inl rfl⟩) ?_
  rintro t (rfl|ht)
  · exact hl.trans (Nat.cast_le.mpr hnk)
  · exact csInf_le (OrderBot.bddBelow _) (Or.inr ((Nat.cast_le.mpr hnk).trans_lt ht))

omit [IsProbabilityMeasure P] in
theorem reaches (hv : ∀ᵐ ω ∂P, energy a g ω v < ∞) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, v ≤ crossing a g n ω := by
  filter_upwards [hv] with ω hw
  obtain ⟨i,hi⟩ := ENNReal.exists_nat_gt hw.ne
  obtain ⟨j,hj⟩ := exists_nat_gt v
  filter_upwards [eventually_ge_atTop i,eventually_ge_atTop j] with n hn hk
  have hs : energy a g ω v ≤ n := hi.le.trans (Nat.cast_le.mpr hn)
  refine le_csInf (show {t : ℝ≥0 | t = n ∨ (n : ℝ≥0∞) < energy a g ω t}.Nonempty
    from ⟨n,Or.inl rfl⟩) ?_
  rintro t (rfl|ht)
  · exact hj.le.trans (Nat.cast_le.mpr hk)
  · exact le_of_not_gt fun hlt => ht.not_ge ((energy_mono a g ω hlt.le).trans hs)

end Group06.Disjoint
#print axioms Group06.Disjoint.stop_integral
end

-- A common stop for the local cost

/-! Common cost stops for the full marked domain, with both the isometric part
and a pathwise L¹ compensator on each stop. -/
open MeasureTheory Filter Set Unified.Stable Unified.Stable.Localization
open scoped NNReal ENNReal Topology
noncomputable section
namespace Group06.Disjoint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Index} {f g : Ω × Point → ℝ} {v : ℝ≥0}

def rootCost (g : Ω × Point → ℝ) (z : Ω × Point) := Real.sqrt (cost (g z)).toReal

omit m in
theorem rootCost_sq (g : Ω × Point → ℝ) (z : Ω × Point) :
    ‖rootCost g z‖ₑ ^ 2 = cost (g z) := by
  have hc : cost (g z) ≠ ∞ := ne_top_of_le_ne_top (show ‖g z‖ₑ ≠ ∞ from eNorm_ne_top) (min_le_right ..)
  rw [rootCost,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hc]

theorem rootCost_pred (h : MarkedPredictable F g) : MarkedPredictable F (rootCost g) :=
  (cost_cont.measurable.comp h).ennreal_toReal.sqrt

omit m in
theorem cost_cap (a : Index) (g : Ω × Point → ℝ) (n : ℕ) (τ : Ω → ℝ≥0)
    (hle : τ ≤ crossing a (rootCost g) n) (ω : Ω) :
    (∫⁻ p, cost (stopped (fun z => ↑(τ z)) g (ω,p)) ∂intensity a) ≤ n := by
  refine le_trans (lintegral_mono ?_) (crossing_bound a (rootCost g) n ω)
  intro p
  by_cases h : (ω,p) ∈ untilSet (fun z => ↑(τ z))
  · have h' : (ω,p) ∈ untilSet (fun z => (crossing a (rootCost g) n z : WithTop ℝ≥0)) :=
      ⟨h.1,h.2.trans (WithTop.coe_le_coe.mpr (hle ω))⟩
    simp only [stopped,indicator_of_mem h,indicator_of_mem h',rootCost_sq,le_refl]
  · simp only [stopped,indicator_of_notMem h,cost_zero]
    exact bot_le

def smallSet (g : Ω × Point → ℝ) := {z | ‖g z‖ₑ ^ 2 ≤ ‖g z‖ₑ}

/-- The split is given by pointwise indicators, so every clipping has the
original support even when g was itself stopped at a closed endpoint. -/
theorem split_cap (h : MarkedPredictable F g) {n : ℕ}
    (hc : ∀ ω, (∫⁻ p, cost (g (ω,p)) ∂intensity a) ≤ n) :
    let S := (smallSet g).indicator g
    let L := (smallSet g)ᶜ.indicator g
    g = S + L ∧ MarkedPredictable F S ∧ MarkedPredictable F L ∧
      MemLp S 2 (P.prod (intensity a)) ∧ LocalOne a P L ∧
      ∀ ω, (∫⁻ p, ‖L (ω,p)‖ₑ ∂intensity a) ≤ n := by
  let S := (smallSet g).indicator g
  let L := (smallSet g)ᶜ.indicator g
  have hm : MeasurableSet[F.predictable.prod inferInstance]
      {p : (ℝ≥0 × Ω) × ℝ × ℝ | (p.1.2,p.1.1,p.2) ∈ smallSet g} := by
    unfold MarkedPredictable at h
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact measurableSet_le (h.eNorm.pow_const 2) h.eNorm
  have hs : MarkedPredictable F S := Measurable.indicator h hm
  have hl : MarkedPredictable F L := Measurable.indicator h hm.compl
  have hs' (z) : ‖S z‖ₑ ^ 2 ≤ cost (g z) := by
    by_cases hz : z ∈ smallSet g
    · rw [show S z = g z from indicator_of_mem hz _]
      exact le_min le_rfl hz
    · simp [S,hz]
  have hl' (ω : Ω) : (∫⁻ p, ‖L (ω,p)‖ₑ ∂intensity a) ≤ n := by
    refine (lintegral_mono ?_).trans (hc ω)
    intro p
    by_cases hz : (ω,p) ∈ smallSet g
    · simp [L,hz]
    · change ‖L (ω,p)‖ₑ ≤ cost (g (ω,p))
      rw [show L (ω,p) = g (ω,p) from indicator_of_mem (mem_compl hz) _]
      exact le_min (le_of_not_ge hz) le_rfl
  refine ⟨?_,hs,hl,?_,?_,hl'⟩
  · ext z
    by_cases hz : z ∈ smallSet g <;> simp [hz]
  · rw [memLp_two_iff_integrable_sq hs.measurable.aestronglyMeasurable]
    refine ⟨(hs.measurable.pow_const (2 : ℕ)).aestronglyMeasurable,?_⟩
    change (∫⁻ z, ‖S z ^ 2‖ₑ ∂P.prod (intensity a)) < ∞
    simp only [Real.eNorm_eq_ofReal_abs,abs_pow,ENNReal.ofReal_pow (abs_nonneg _)]
    simp only [← Real.eNorm_eq_ofReal_abs]
    rw [lintegral_prod _ (hs.measurable.eNorm.pow_const (2 : ℕ)).aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono (g:=fun _ => (n:ℝ≥0∞))
      fun ω => (lintegral_mono fun p => hs' (ω,p)).trans (hc ω)) ?_
    simp
  · intro T
    exact ae_of_all P fun ω => lt_of_le_of_lt
      ((setLIntegral_le_lintegral _ _).trans (hl' ω)) (ENNReal.natCast_lt_top _)

end Group06.Disjoint
#print axioms Group06.Disjoint.cost_cap
#print axioms Group06.Disjoint.split_cap
end

-- The four mixed products control the large marks

/-! Large-mark passage: four square-integrable pairings control one
integrable dominating product. Neither coordinate needs a second moment in
the limit. Bounds here are pointwise in the deterministic observation time. -/
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace Group06.Disjoint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private theorem lower_fatou {f : ℕ → Ω → ℝ} {x c : Ω → ℝ} {K : ℝ}
    (hi : ∀ n, Integrable (f n) P)
    (he : ∀ n, (∫ ω, f n ω ∂P) ≤ K)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (x ω)))
    (hc : Integrable c P)
    (hn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ f n ω + c ω) : Integrable x P := by
  have hm : AEStronglyMeasurable x P :=
    aestronglyMeasurable_of_tendsto_ae _ (fun n => (hi n).1) hl
  have hb : Integrable (x + c) P := by
    refine ⟨hm.add hc.1,?_⟩
    change (∫⁻ ω, ‖(x+c) ω‖ₑ ∂P) < ∞
    refine lt_of_le_of_lt ?_ (show ENNReal.ofReal (K + ∫ ω, c ω ∂P) < ∞ from ENNReal.ofReal_lt_top)
    let g := fun n ω => ‖(f n + c) ω‖ₑ
    have h : (fun ω => ‖(x+c) ω‖ₑ) =ᵐ[P] fun ω => liminf (fun n => g n ω) atTop := by
      filter_upwards [hl] with ω hw
      exact (hw.add (tendsto_const_nhds (x:=c ω))).eNorm.liminf_eq.symm
    rw [lintegral_congr_ae h]
    refine (lintegral_liminf_le' (f:=g) (fun n => ((hi n).add hc).aemeasurable.eNorm)).trans ?_
    apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards with n
    have hn' : 0 ≤ᵐ[P] (f n + c) := hn n
    have heq : g n =ᵐ[P] fun ω => ENNReal.ofReal ((f n + c) ω) := by
      filter_upwards [hn'] with ω hw
      exact (Real.eNorm_eq_ofReal_abs _).trans (congrArg ENNReal.ofReal (abs_of_nonneg hw))
    rw [lintegral_congr_ae heq,← ofReal_integral_eq_lintegral_ofReal ((hi n).add hc) hn',
      integral_add' (hi n) hc]
    exact ENNReal.ofReal_le_ofReal (add_le_add_left (he n) _)
  simpa only [add_sub_cancel_right] using hb.sub hc

/-- X is the nonnegative stopped value (zero off the initial test event).
x n retains the full small-jump martingale and clips only the large part.
u n is twice its compensator bound plus the compensated absolute large
part with the same clipping. U is the corresponding uncut envelope. -/
structure TailControl (P : Measure Ω) (x u : ℕ → Ω → ℝ) (X U : Ω → ℝ) : Prop where
  value : ∀ᵐ ω ∂P, Tendsto (fun n => x n ω) atTop (𝓝 (X ω))
  envelope : ∀ᵐ ω ∂P, Tendsto (fun n => u n ω) atTop (𝓝 (U ω))
  pos : ∀ᵐ ω ∂P, 0 ≤ X ω ∧ 0 ≤ U ω
  bound : ∀ n, ∀ᵐ ω ∂P, |x n ω - X ω| ≤ U ω ∧ 0 ≤ u n ω ∧ u n ω ≤ 2 * U ω

variable {x y u w : ℕ → Ω → ℝ} {X Y U V : Ω → ℝ} {K : ℝ}

def Paid (P : Measure Ω) (x y : ℕ → Ω → ℝ) (K : ℝ) : Prop :=
  ∀ n, Integrable (x n * y n) P ∧ (∫ ω, (x n * y n) ω ∂P) ≤ K

/-- Deduced from the four mixed square-integrable tests at the same time,
not from uniform integrability of the products. -/
theorem domination (a : TailControl P x u X U) (b : TailControl P y w Y V)
    (h1 : Paid P u w K) (h2 : Paid P u y K) (h3 : Paid P x w K) (h4 : Paid P x y K) :
    Integrable ((X + U) * (Y + V)) P ∧
      ∀ n, ∀ᵐ ω ∂P, ‖(x n * y n) ω‖ ≤ ((X + U) * (Y + V)) ω := by
  have uv : Integrable (U * V) P := by
    refine lower_fatou (fun n => (h1 n).1) (fun n => (h1 n).2) ?_
      (integrable_const (0 : ℝ)) ?_
    · filter_upwards [a.envelope,b.envelope] with ω h k using h.mul k
    intro n
    filter_upwards [a.bound n,b.bound n] with ω h k
    exact add_nonneg (mul_nonneg h.2.1 k.2.1) le_rfl
  have uy : Integrable (U * Y) P := by
    refine lower_fatou (fun n => (h2 n).1) (fun n => (h2 n).2) ?_ (uv.const_mul 2) ?_
    · filter_upwards [a.envelope,b.value] with ω h k using h.mul k
    intro n
    filter_upwards [a.bound n,b.bound n,b.pos] with ω h k l
    simp only [Pi.mul_apply]
    nlinarith [mul_nonneg h.2.1 (show 0 ≤ y n ω + V ω by linarith [(abs_le.mp k.1).1,l.1]),
      mul_le_mul_of_nonneg_right h.2.2 l.2]
  have xv : Integrable (X * V) P := by
    refine lower_fatou (fun n => (h3 n).1) (fun n => (h3 n).2) ?_ (uv.const_mul 2) ?_
    · filter_upwards [a.value,b.envelope] with ω h k using h.mul k
    intro n
    filter_upwards [a.bound n,b.bound n,a.pos] with ω h k l
    simp only [Pi.mul_apply]
    nlinarith [mul_nonneg (show 0 ≤ x n ω + U ω by linarith [(abs_le.mp h.1).1,l.1]) k.2.1,
      mul_le_mul_of_nonneg_left k.2.2 l.2]
  have xy : Integrable (X * Y) P := by
    refine lower_fatou (fun n => (h4 n).1) (fun n => (h4 n).2) ?_
      ((uy.add xv).add (uv.const_mul 3)) ?_
    · filter_upwards [a.value,b.value] with ω h k using h.mul k
    intro n
    filter_upwards [a.bound n,b.bound n,a.pos,b.pos] with ω h k l p
    simp only [Pi.mul_apply,Pi.add_apply]
    obtain ⟨hx1,hx2⟩ := abs_le.mp h.1
    obtain ⟨hy1,hy2⟩ := abs_le.mp k.1
    nlinarith [mul_nonneg (show 0 ≤ x n ω + U ω by linarith [l.1])
      (show 0 ≤ y n ω + V ω by linarith [p.1]),
      mul_le_mul_of_nonneg_left (show y n ω ≤ Y ω + V ω by linarith) l.2,
      mul_le_mul_of_nonneg_right (show x n ω ≤ X ω + U ω by linarith) p.2]
  constructor
  · rw [add_mul,mul_add,mul_add]
    exact (xy.add xv).add (uy.add uv)
  intro n
  filter_upwards [a.bound n,b.bound n,a.pos,b.pos] with ω h k l p
  simp only [Pi.mul_apply,Pi.add_apply,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (abs_le.mpr (by constructor <;> linarith [(abs_le.mp h.1).1,(abs_le.mp h.1).2,l.1]))
    (abs_le.mpr (by constructor <;> linarith [(abs_le.mp k.1).1,(abs_le.mp k.1).2,p.1]))
    (abs_nonneg _) (add_nonneg l.1 l.2)


/-- Pairings of all four clipped fields are true martingales, so on each
past event the main product passes to the limit by the preceding bound. -/
theorem large_mark_limit {ι : Type*} [Preorder ι] {G : Filtration ι m}
    {x y u w : ℕ → ι → Ω → ℝ} {X Y U V : ι → Ω → ℝ}
    (a : ∀ t, TailControl P (fun n => x n t) (fun n => u n t) (X t) (U t))
    (b : ∀ t, TailControl P (fun n => y n t) (fun n => w n t) (Y t) (V t))
    (h1 : ∀ n, Martingale (u n * w n) G P)
    (h2 : ∀ n, Martingale (u n * y n) G P)
    (h3 : ∀ n, Martingale (x n * w n) G P)
    (h4 : ∀ n, Martingale (x n * y n) G P)
    (i : ι) (hi : ∀ j, i ≤ j) (C : ℝ)
    (hinit : ∀ n, ∀ᵐ ω ∂P, |x n i ω| ≤ C ∧ |u n i ω| ≤ C ∧ |y n i ω| ≤ C ∧ |w n i ω| ≤ C)
    (had : StronglyAdapted G (X * Y)) : Martingale (X * Y) G P := by
  have paid {f g : ℕ → ι → Ω → ℝ} (hm : ∀ n, Martingale (f n * g n) G P)
      (hf : ∀ n, ∀ᵐ ω ∂P, |f n i ω| ≤ C ∧ |g n i ω| ≤ C) (t : ι) :
      Paid P (fun n => f n t) (fun n => g n t) (C*C) := by
    intro n
    refine ⟨(hm n).integrable t,?_⟩
    have e := (hm n).setIntegral_eq (hi t) MeasurableSet.univ
    rw [setIntegral_univ,setIntegral_univ] at e
    change (∫ ω, (f n * g n) t ω ∂P) ≤ C*C
    rw [← e]
    have h : (f n * g n) i ≤ᵐ[P] fun _ => C*C := by
      filter_upwards [hf n] with ω hw
      exact (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul hw.1 hw.2 (abs_nonneg _) ((abs_nonneg _).trans hw.1)))
    simpa using integral_mono_ae ((hm n).integrable i) (integrable_const (C*C)) h
  have hd (t : ι) := domination (a t) (b t)
    (paid h1 (fun n => (hinit n).mono fun _ h => ⟨h.2.1,h.2.2.2⟩) t)
    (paid h2 (fun n => (hinit n).mono fun _ h => ⟨h.2.1,h.2.2.1⟩) t)
    (paid h3 (fun n => (hinit n).mono fun _ h => ⟨h.1,h.2.2.2⟩) t)
    (paid h4 (fun n => (hinit n).mono fun _ h => ⟨h.1,h.2.2.1⟩) t)
  have hint (t : ι) : Integrable ((X*Y) t) P := by
    apply (hd t).1.mono' ((had t).mono (G.le t)).aestronglyMeasurable
    filter_upwards [(a t).pos,(b t).pos] with ω hx hy
    simp only [Pi.mul_apply,Pi.add_apply,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg hx.1,abs_of_nonneg hy.1]
    exact mul_le_mul (le_add_of_nonneg_right hx.2) (le_add_of_nonneg_right hy.2)
      hy.1 (add_nonneg hx.1 hx.2)
  have hlim (t : ι) (A : Set Ω) :
      Tendsto (fun n => ∫ ω in A, (x n * y n) t ω ∂P) atTop (𝓝 (∫ ω in A, (X*Y) t ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence ((X t + U t) * (Y t + V t))
      (fun n => ((h4 n).integrable t).1.restrict) (hd t).1.integrableOn
      (fun n => ae_restrict_of_ae ((hd t).2 n)) (ae_restrict_of_ae ?_)
    filter_upwards [(a t).value,(b t).value] with ω h k using h.mul k
  refine ⟨had,?_⟩
  intro r t hrt
  refine (ae_eq_condExp_of_forall_setIntegral_eq (G.le r) (hint t)
    (fun _ _ _ => (hint r).integrableOn) ?_ (had r).aestronglyMeasurable).symm
  intro A hA _
  exact tendsto_nhds_unique ((hlim r A).congr' (.of_forall fun n =>
    (h4 n).setIntegral_eq hrt hA)) (hlim t A)

end Group06.Disjoint
#print axioms Group06.Disjoint.domination

#print axioms Group06.Disjoint.large_mark_limit
end

-- Upper bounds for the compensated parts of finite variation

/-! Concrete envelope for the actual finite-variation part of the
compensated integral. The same cutoff is used in both terms. -/
open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Group06.Disjoint

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Index} {g : Ω × Point → ℝ}

def clip (a : Index) (g : Ω × Point → ℝ) (n : ℕ) :=
  (commonSet a g g n).indicator g

def clipAbs (a : Index) (g : Ω × Point → ℝ) (n : ℕ) :=
  (commonSet a g g n).indicator (fun z => |g z|)

theorem clip_approx (h : MarkedPredictable F g) (a : Index) :
    Approx a F g (clip a g) ∧ Approx a F (fun z => |g z|) (clipAbs a g) :=
  ⟨common_approx a h h h (fun _ => le_add_of_nonneg_right (abs_nonneg _)),
    common_approx a h h (continuous_abs.measurable.comp h)
      (fun z => by rw [abs_abs]; exact le_add_of_nonneg_right (abs_nonneg _))⟩

private theorem expense {μ : Measure Point} {ω : Ω}
    (h : Integrable (fun p => g (ω,p)) μ) (hg : MarkedPredictable F g) (a : Index) (n : ℕ) :
    (∫ p, clipAbs a g n (ω,p) ∂μ) ∈ Icc 0 (∫ p, |g (ω,p)| ∂μ) ∧
    |(∫ p, clip a g n (ω,p) ∂μ) - ∫ p, g (ω,p) ∂μ| ≤ ∫ p, |g (ω,p)| ∂μ := by
  have hm : MeasurableSet {p : Point | (ω,p) ∈ commonSet a g g n} := by
    have hh : Measurable (fun p => |g (ω,p)|) := continuous_abs.measurable.comp (hg.measurable.comp measurable_prodMk_left)
    exact (exhaustion a n).measurable.inter
      ((measurableSet_le hh (measurable_const (a:=(n:ℝ)))).inter (measurableSet_le hh (measurable_const (a:=(n:ℝ)))))
  let E := {p : Point | (ω,p) ∈ commonSet a g g n}
  have hc : (fun p => clip a g n (ω,p)) = E.indicator (fun p => g (ω,p)) := by
    funext p; simp [clip,E,indicator]
  have hd : (fun p => clipAbs a g n (ω,p)) = E.indicator (fun p => |g (ω,p)|) := by
    funext p; simp [clipAbs,E,indicator]
  rw [hc,hd,integral_indicator hm,integral_indicator hm]
  have hl (S : Set Point) : (∫ p in S, |g (ω,p)| ∂μ) ≤ ∫ p, |g (ω,p)| ∂μ :=
    setIntegral_le_integral h.abs (ae_of_all _ fun _ => abs_nonneg _)
  refine ⟨⟨integral_nonneg fun _ => abs_nonneg _,hl E⟩,?_⟩
  rw [abs_sub_comm,← setIntegral_compl hm h]
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (μ:=μ.restrict Eᶜ) (fun p => g (ω,p))).trans (hl Eᶜ)

theorem tail_value (D : MarkedPRM a P F) (h : MarkedPredictable F g) (hl : LocalOne a P g)
    (C : ℝ) (hC : 0 ≤ C) (hc : ∀ ω, (∫⁻ p, ‖g (ω,p)‖ₑ ∂intensity a) ≤ ENNReal.ofReal C)
    (t : ℝ≥0) (B : Set Ω) (S : Ω → ℝ)
    (hn : ∀ᵐ ω ∂P, ω ∈ B → 0 ≤ S ω + D.value g t ω) :
    TailControl P (fun n => B.indicator (S + D.value (clip a g n) t))
      (fun n => B.indicator (fun ω => 2*C + D.value (clipAbs a g n) t ω))
      (B.indicator (S + D.value g t))
      (B.indicator (fun ω => 2*C + D.value (fun z => |g z|) t ω)) := by
  obtain ⟨hx,hu⟩ := clip_approx h a
  have hsec := hl.integrable h t
  have hN := D.integrable_N h hl t
  have bound (n : ℕ) : ∀ᵐ ω ∂P,
      let u := 2*C + D.value (fun z => |g z|) t ω
      let k := 2*C + D.value (clipAbs a g n) t ω
      0 ≤ u ∧ |D.value (clip a g n) t ω - D.value g t ω| ≤ u ∧ 0 ≤ k ∧ k ≤ 2*u := by
    filter_upwards [hsec,hN] with ω hv hw
    dsimp only [MarkedPRM.value,raw]
    have hi : (∫ p in {p : Point | p.1 ≤ t}, |g (ω,p)| ∂intensity a) ≤ C := by
      apply (ENNReal.ofReal_le_ofReal_iff hC).mp
      rw [ofReal_integral_eq_lintegral_ofReal hv.abs (ae_of_all _ fun _ => abs_nonneg _)]
      simpa only [Real.eNorm_eq_ofReal_abs] using
        (setLIntegral_le_lintegral {p : Point | p.1 ≤ t} (fun p => ‖g (ω,p)‖ₑ)).trans (hc ω)
    obtain ⟨⟨h1,h2⟩,h3⟩ := expense hv h a n
    obtain ⟨⟨h4,h5⟩,h6⟩ := expense hw h a n
    rcases abs_le.mp h3 with ⟨p,q⟩
    rcases abs_le.mp h6 with ⟨r,s⟩
    simp only [abs_le]
    constructor
    · linarith
    · exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  constructor
  · filter_upwards [hsec,hN] with ω hv hw
    by_cases he : ω ∈ B
    · simp only [indicator_of_mem he,Pi.add_apply]
      exact tendsto_const_nhds.add ((hx.section_limit hw).sub (hx.section_limit hv))
    · simp [he]
  · filter_upwards [hsec,hN] with ω hv hw
    by_cases he : ω ∈ B
    · simp only [indicator_of_mem he]
      exact tendsto_const_nhds.add ((hu.section_limit hw.abs).sub (hu.section_limit hv.abs))
    · simp [he]
  · filter_upwards [hn,bound 0] with ω hp hb
    by_cases he : ω ∈ B
    · simp only [indicator_of_mem he,Pi.add_apply]
      exact ⟨hp he,hb.1⟩
    · simp [he]
  intro n
  filter_upwards [bound n] with ω hb
  by_cases he : ω ∈ B
  · simp only [indicator_of_mem he,Pi.add_apply,add_sub_add_left_eq_sub]
    exact hb.2
  · simp [he]

end Group06.Disjoint
#print axioms Group06.Disjoint.tail_value
end

-- The compensated integral with its original local-cost domain

open MeasureTheory Filter Set Unified.Stable Unified.Stable.Localization
open scoped NNReal ENNReal Topology
noncomputable section
namespace Group06.Disjoint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
  {s v : ℝ≥0} {a : Index} {D : MarkedPRM a P F}
  {f g : Ω × Point → ℝ} {X Y I J : ℝ≥0 → Ω → ℝ}

private def sqLoc (h : MemLp g 2 (P.prod (intensity a))) (F : Filtration ℝ≥0 m) :
    Localization a P F g :=
  ⟨fun n _ => ↑(n:ℝ≥0),fun n => isStoppingTime_const F (n : ℝ≥0),
    fun n => stopped_memLp (isStoppingTime_const F (n : ℝ≥0)) h,
    fun t => ae_of_all P fun _ => by
      obtain ⟨n,hn⟩ := exists_nat_gt t
      exact ⟨n,WithTop.coe_le_coe.mpr hn.le⟩⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
private theorem square_id (hp : MarkedPredictable F g) (hg : MemLp g 2 (P.prod (intensity a)))
    (hi : Unified.Stable.IsIntegral D (fun ω p => g (ω,p)) I) (t : ℝ≥0) :
    I t =ᵐ[P] D.process hp hg t :=
  (hi.localized_eq hp (sqLoc hg F) t).trans (D.localized_of_square hp (sqLoc hg F) hg t)

private theorem add_simple (D : MarkedPRM a P F)
    (hp : MarkedPredictable F g) (hg : MemLp g 2 (P.prod (intensity a)))
    (hf : SimpleWindow a F f) (t : ℝ≥0) :
    D.process (f:=g+f) (Measurable.add hp hf.pred) (hg.add hf.square) t =ᵐ[P]
      D.process hp hg t + D.value f t := by
  have hc := (sqLoc hg F).cost_finite
  have hr : Unified.Stable.IsIntegral D (fun ω p => f (ω,p)) (D.value f) := by
    have hm := D.integral_spec (sqLoc (P:=P) hf.square F).cost_finite hf.pred
    exact hm.congr_path (hm.localized_unique hf.pred (sqLoc hf.square F) (D.value_cadlag hf)
      (fun r => (D.value_ae hf r).trans (D.localized_of_square hf.pred (sqLoc hf.square F)
        hf.square r).symm))
  have k := Unified.Stable.IsIntegral.add (g:=g) (f:=f) (D.integral_spec hc hp) hr
    hc (sqLoc hf.square F).cost_finite hp hf.pred
  exact (square_id (g:=g+f) (Measurable.add hp hf.pred) (hg.add hf.square) k t).symm.trans
    ((square_id hp hg (D.integral_spec hc hp) t).add EventuallyEq.rfl)

def Account (D : MarkedPRM a P F) (s : ℝ≥0) (B : Set Ω)
    (base : Ω → ℝ) (H : Ω × Point → ℝ) (x : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ (p : MarkedPredictable F H) (q : MemLp H 2 (P.prod (intensity a))),
    ∀ t, x t =ᵐ[P] B.indicator
      (fun ω => base ω + (D.process p q t ω - D.process p q s ω))

omit [F.IsRightContinuous] in
private theorem paid_mart {B : Set Ω} {b c : Ω → ℝ}
    (hx : Account D s B b f X) (hy : Account D s B c g Y)
    (hb : MeasurableSet[F s] B) (h1 : Measurable[F s] b) (h2 : Measurable[F s] c)
    (C : ℝ) (hc : 0 ≤ C) (hd : ∀ ω ∈ B, ‖b ω‖ ≤ C ∧ ‖c ω‖ ≤ C)
    (hz : ∀ᵐ z ∂P.prod (intensity a), z.2.1 ∈ Ioc s v → f z * g z = 0) :
    Martingale (fun t : Icc s v => X t * Y t) (interval F s v) P := by
  obtain ⟨p,q,hx⟩ := hx
  obtain ⟨r,k,hy⟩ := hy
  let V := fun t => B.indicator
    ((D.process p q t + (B.indicator b - D.process p q s)) *
     (D.process r k t + (B.indicator c - D.process r k s)))
  have h := marked_pair D p r q k hz
  have hL {e : Ω → ℝ} (he : Measurable[F s] e) (hh : ∀ ω ∈ B, ‖e ω‖ ≤ C) :
      MemLp (B.indicator e) 2 P := by
    apply MemLp.of_bound (((he.indicator hb).mono (F.le _) le_rfl).aestronglyMeasurable) C
    filter_upwards with ω
    by_cases hw : ω ∈ B
    · rw [indicator_of_mem hw]; exact hh ω hw
    · rw [indicator_of_notMem hw,norm_zero]; exact hc
  have hb' : Measurable[F s] (B.indicator b - D.process p q s) := (h1.indicator hb).sub (h.lm.1 s).measurable
  have hc' : Measurable[F s] (B.indicator c - D.process r k s) := (h2.indicator hb).sub (h.rm.1 s).measurable
  have ib := (hL h1 (fun ω hω => (hd ω hω).1)).sub (h.lp s)
  have ic := (hL h2 (fun ω hω => (hd ω hω).2)).sub (h.rp s)
  refine mart_of_eq (Z:=X*Y) (V:=V) ?_ ?_ ?_
  · intro t _
    filter_upwards [hx t,hy t] with ω he hf
    by_cases hω : ω ∈ B <;> simp [V,Pi.mul_apply,he,hf,hω]
    ring
  · intro t ht
    have l := F.mono ht.1
    exact ((((h.lm.1 t).measurable.add (hb'.mono l le_rfl)).mul
      ((h.rm.1 t).measurable.add (hc'.mono l le_rfl))).indicator (l _ hb))
  intro i j hs hij hv
  exact (condExp_indicator (((h.lp j).add ib).integrable_mul ((h.rp j).add ic))
    (F.mono hs _ hb)).trans (shifted h hb' hc' ib ic hs hij hv).indicator

omit m in
private theorem val_zero_aux (f : Ω × Point → ℝ) (h : ∀ z, z.2.1 ≤ s → f z = 0)
    (ω : Ω) (ν : Measure Point) : (∫ p in {p : Point | p.1 ≤ s}, f (ω,p) ∂ν) = 0 := by
  refine (integral_congr_ae (g:=fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
  filter_upwards [ae_restrict_mem (measurableSet_le measurable_fst measurable_const)]
    with p hp using h (ω,p) hp

omit [F.IsComplete P] [F.IsRightContinuous] in
private theorem val_zero (D : MarkedPRM a P F) (h : ∀ z, z.2.1 ≤ s → f z = 0) (ω : Ω) :
    D.value f s ω = 0 := by
  rw [MarkedPRM.value,raw,val_zero_aux f h ω,val_zero_aux f h ω,sub_self]

structure Ledger (D : MarkedPRM a P F) (s v : ℝ≥0) (B : Set Ω) (b : Ω → ℝ)
    (g : Ω × Point → ℝ) (X : ℝ≥0 → Ω → ℝ) (n : ℕ) where
  x : ℕ → ℝ≥0 → Ω → ℝ
  u : ℕ → ℝ≥0 → Ω → ℝ
  U : ℝ≥0 → Ω → ℝ
  p : ℕ → Ω × Point → ℝ
  q : ℕ → Ω × Point → ℝ
  real : ∀ i, Account D s B b (p i) (x i)
  major : ∀ i, Account D s B (fun _ => 2*(n:ℝ)) (q i) (u i)
  support : ∀ i z, g z = 0 → p i z = 0 ∧ q i z = 0
  tail : ∀ t ∈ Icc s v, TailControl P (fun i => x i t) (fun i => u i t) (B.indicator (X t)) (U t)

private theorem ledger_exists {n : ℕ} (B : Set Ω) (b : Ω → ℝ) (h : MarkedPredictable F g)
    (hi : Unified.Stable.IsIntegral D (fun ω p => g (ω,p)) I)
    (h0 : ∀ z, z.2.1 ≤ s → g z = 0)
    (hc : ∀ ω, (∫⁻ p, cost (g (ω,p)) ∂intensity a) ≤ n)
    (he : ∀ t ∈ Icc s v, ∀ᵐ ω ∂P, X t ω = b ω + (I t ω - I s ω))
    (hn : ∀ᵐ ω ∂P, ∀ t ∈ Icc s v, 0 ≤ X t ω) :
    Nonempty (Ledger D s v B b g X n) := by
  let S := (smallSet g).indicator g
  let L := (smallSet g)ᶜ.indicator g
  obtain ⟨hsum,hs,hl,hS,hL,hc'⟩ := split_cap (P:=P) h hc
  let M := D.process hs hS
  let W := fun t => b + (M t - M s)
  have hzero (z) (hz : g z = 0) : S z = 0 ∧ L z = 0 := by simp [S,L,indicator,hz]
  have hv (ω) : D.value L s ω = 0 := val_zero D (fun z hz => (hzero z (h0 z hz)).2) ω
  have heq (t : ℝ≥0) : I t =ᵐ[P] M t + D.value L t := by
    have hu := (sqLoc hS F).cost_finite
    have h1 := D.integral_spec hu hs
    have h2 := (D.canonical_iff L (D.value L)).mp (D.converges_one hl hL)
    have h3 := Unified.Stable.IsIntegral.add (g:=S) (f:=L) h1 h2 hu hL.localCost hs hl
    have h4 : Unified.Stable.IsIntegral D (fun ω p => g (ω,p)) (D.integral hu hs + D.value L) := by
      convert h3 using 1
      funext ω p
      exact congrFun hsum (ω,p)
    filter_upwards [hi.unique h4,square_id hs hS h1 t] with ω hi' hs'
    exact (hi' t).trans (congrArg (· + D.value L t ω) hs')
  obtain ⟨hA,hB⟩ := clip_approx hl a
  let x := fun i t => B.indicator (W t + D.value (clip a L i) t)
  let u := fun i t => B.indicator (fun ω => 2*(n:ℝ) + D.value (clipAbs a L i) t ω)
  let U := fun t => B.indicator (fun ω => 2*(n:ℝ) + D.value (fun z => |L z|) t ω)
  refine ⟨⟨x,u,U,fun i => S + clip a L i,clipAbs a L,?_,?_,?_,?_⟩⟩
  · intro i
    have hv' : SimpleWindow a F (clip a L i) := hA.finite i
    refine ⟨Measurable.add hs hv'.pred,hS.add hv'.square,?_⟩
    intro t
    have h0' (z : Ω × Point) (hz : z.2.1 ≤ s) : clip a L i z = 0 := by
      simp [clip,indicator,(hzero z (h0 z hz)).2]
    filter_upwards [add_simple D hs hS hv' t,add_simple D hs hS hv' s] with ω ht hs'
    by_cases hω : ω ∈ B
    · simp only [x,W,M,indicator_of_mem hω,Pi.add_apply,Pi.sub_apply,ht,hs',val_zero D h0' ω]
      ring
    · simp [x,hω]
  · intro i
    have hv' : SimpleWindow a F (clipAbs a L i) := hB.finite i
    refine ⟨hv'.pred,hv'.square,?_⟩
    intro t
    have h0' (z : Ω × Point) (hz : z.2.1 ≤ s) : clipAbs a L i z = 0 := by
      simp [clipAbs,indicator,(hzero z (h0 z hz)).2]
    filter_upwards [D.value_ae hv' t,D.value_ae hv' s] with ω ht hs'
    by_cases hω : ω ∈ B
    · simp only [u,indicator_of_mem hω,← hs',← ht,val_zero D h0' ω,sub_zero]
    · simp [u,hω]
  · intro i z hz
    simp [clip,clipAbs,indicator,(hzero z hz).1,(hzero z hz).2]
  intro t ht
  have e : X t =ᵐ[P] W t + D.value L t := by
    filter_upwards [he t ht,heq t,heq s] with ω ha hb hc''
    simp only [ha,hb,hc'',hv,Pi.add_apply,Pi.sub_apply,W]
    ring
  have hbound := tail_value D hl hL n (by positivity) (by simpa using hc') t B (W t)
    (by
      filter_upwards [e,hn] with ω hω hp _
      exact (hp t ht).trans_eq hω)
  have ea : B.indicator (X t) =ᵐ[P] B.indicator (W t + D.value L t) := e.indicator
  refine ⟨?_,hbound.envelope,?_,?_⟩
  · filter_upwards [ea,hbound.value] with ω he' hh
    rw [he']; exact hh
  · filter_upwards [ea,hbound.pos] with ω he' hh
    rw [he']; exact hh
  · intro i
    filter_upwards [ea,hbound.bound i] with ω he' hh
    rw [he']; exact hh

omit [IsProbabilityMeasure P] [F.IsRightContinuous] in
private theorem adapted_limit {t : ℝ≥0} {x : ℕ → Ω → ℝ} {y : Ω → ℝ}
    (hx : ∀ n, Measurable[F t] (x n))
    (he : ∀ᵐ ω ∂P, Tendsto (fun n => x n ω) atTop (𝓝 (y ω))) : Measurable[F t] y := by
  let G := {ω | Tendsto (fun n => x n ω) atTop (𝓝 (y ω))}
  have hm : MeasurableSet[F t] G :=
    (Filtration.IsComplete.measurableSet_of_null (𝓕:=F) (μ:=P)
      (show P Gᶜ = 0 from mem_ae_iff.mp he) t).of_compl
  have hi : Measurable[F t] (G.indicator y) := by
    let : MeasurableSpace Ω := F t
    apply measurable_of_tendsto_metrizable (f:=fun n => G.indicator (x n))
      (fun n => (hx n).indicator hm)
    apply tendsto_pi_nhds.mpr
    intro ω
    by_cases hw : ω ∈ G
    · simp only [indicator_of_mem hw]
      exact hw
    · simp [hw]
  intro A hA
  apply Filtration.IsComplete.measurableSet_of_ae_eq (𝓕:=F) (μ:=P) (hi hA)
  filter_upwards [show ∀ᵐ ω ∂P, ω ∈ G from he] with ω h
  simp [h]

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem Account.start {B : Set Ω} {b : Ω → ℝ} (h : Account D s B b f X) :
    X s =ᵐ[P] B.indicator b := by
  obtain ⟨p,q,he⟩ := h
  simpa using he s

private theorem ledgers_product {B : Set Ω} {b c : Ω → ℝ} {n : ℕ}
    (hsv : s ≤ v) (hb : MeasurableSet[F s] B) (h1 : Measurable[F s] b) (h2 : Measurable[F s] c)
    (hd : ∀ ω ∈ B, ‖b ω‖ ≤ (n:ℝ) ∧ ‖c ω‖ ≤ (n:ℝ))
    (hz : ∀ᵐ z ∂P.prod (intensity a), z.2.1 ∈ Ioc s v → f z * g z = 0)
    (L : Ledger D s v B b f X n) (R : Ledger D s v B c g Y n) :
    Martingale (fun t : Icc s v => B.indicator (X t * Y t)) (interval F s v) P := by
  have dis (i) : ∀ᵐ z ∂P.prod (intensity a), z.2.1 ∈ Ioc s v →
      (L.p i z = 0 ∧ L.q i z = 0) ∨ (R.p i z = 0 ∧ R.q i z = 0) := by
    filter_upwards [hz] with z h ht
    exact (mul_eq_zero.mp (h ht)).imp (L.support i z) (R.support i z)
  let C := 2*(n:ℝ)
  have hC : 0 ≤ C := by unfold C; positivity
  have hcn : (n:ℝ) ≤ C := by unfold C; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hn : ‖C‖ ≤ C := by rw [Real.norm_eq_abs,abs_of_nonneg hC]
  have hA (i) := paid_mart (s:=s) (v:=v) (L.major i) (R.major i) hb
    measurable_const measurable_const C hC (fun _ _ => ⟨hn,hn⟩)
    ((dis i).mono fun _ h t => mul_eq_zero.mpr ((h t).imp And.right And.right))
  have hB (i) := paid_mart (s:=s) (v:=v) (L.major i) (R.real i) hb
    measurable_const h2 C hC (fun _ h => ⟨hn,(hd _ h).2.trans hcn⟩)
    ((dis i).mono fun _ h t => mul_eq_zero.mpr ((h t).imp And.right And.left))
  have hD (i) := paid_mart (s:=s) (v:=v) (L.real i) (R.major i) hb
    h1 measurable_const C hC (fun _ h => ⟨(hd _ h).1.trans hcn,hn⟩)
    ((dis i).mono fun _ h t => mul_eq_zero.mpr ((h t).imp And.left And.right))
  have hE (i) := paid_mart (s:=s) (v:=v) (L.real i) (R.real i) hb
    h1 h2 n (by positivity) hd
    ((dis i).mono fun _ h t => mul_eq_zero.mpr ((h t).imp And.left And.left))
  let i : Icc s v := ⟨s,le_rfl,hsv⟩
  have he : (fun t : Icc s v => B.indicator (X t * Y t)) =
      (fun t : Icc s v => B.indicator (X t)) * (fun t : Icc s v => B.indicator (Y t)) := by
    funext t ω
    by_cases h : ω ∈ B <;> simp [h]
  rw [he]
  refine large_mark_limit (x:=fun n (t : Icc s v) => L.x n t)
    (y:=fun n t => R.x n t) (u:=fun n t => L.u n t) (w:=fun n t => R.u n t)
    (U:=fun t => L.U t) (V:=fun t => R.U t)
    (fun t => L.tail t t.property) (fun t => R.tail t t.property)
    hA hB hD hE i (fun j => j.property.1) C ?_ ?_
  · intro k
    filter_upwards [(L.real k).start,(L.major k).start,(R.real k).start,(R.major k).start]
      with ω h j l p
    change |L.x k s ω| ≤ C ∧ |L.u k s ω| ≤ C ∧ |R.x k s ω| ≤ C ∧ |R.u k s ω| ≤ C
    rw [h,j,l,p]
    by_cases hω : ω ∈ B
    · simp only [indicator_of_mem hω,← Real.norm_eq_abs]
      exact ⟨(hd ω hω).1.trans hcn,hn,(hd ω hω).2.trans hcn,hn⟩
    · simp [hω,hC]
  intro t
  apply Measurable.stronglyMeasurable
  refine adapted_limit (P:=P) (F:=F) (t:=t.val)
    (x:=fun n => L.x n t * R.x n t) (fun n => ((hE n).1 t).measurable) ?_
  filter_upwards [(L.tail t t.property).value,(R.tail t t.property).value]
    with ω h k using h.mul k

/-- Full local-cost version, including the infinite-second-moment tail
of a stable driver. Only the original two compensated integrals are input. -/
theorem disjoint_stable_product (hsv : s ≤ v)
    (hi : Compensated D f I) (hj : Compensated D g J)
    (hd : ∀ᵐ z ∂P.prod (intensity a), z.2.1 ∈ Ioc s v → f z * g z = 0)
    (hx : Measurable[F s] (X s)) (hy : Measurable[F s] (Y s))
    (hn : ∀ᵐ ω ∂P, ∀ t ∈ Icc s v, 0 ≤ X t ω ∧ 0 ≤ Y t ω)
    (ex : ∀ᵐ ω ∂P, ∀ t ∈ Icc s v, X t ω = X s ω + (I t ω - I s ω))
    (ey : ∀ᵐ ω ∂P, ∀ t ∈ Icc s v, Y t ω = Y s ω + (J t ω - J s ω)) :
    ProductResult P F s v X Y := by
  let u := (futureSet s univ).indicator f
  let w := (futureSet s univ).indicator g
  have p : MarkedPredictable F u := (hi.after s).predictable
  have q : MarkedPredictable F w := (hj.after s).predictable
  let τ := fun n ω => min (crossing a (rootCost u) n ω) (crossing a (rootCost w) n ω)
  let σ := fun n ω => (τ n ω : WithTop ℝ≥0)
  let ρ := fun n ω => max (σ n ω) (s : WithTop ℝ≥0)
  have hσ (n) : IsStoppingTime F (σ n) :=
    (crossing_stop (rootCost_pred p) a n).min (crossing_stop (rootCost_pred q) a n)
  have r1 : ∀ᵐ ω ∂P, energy a (rootCost u) ω v < ∞ := by
    simpa only [energy,rootCost_sq,spent,u] using (hi.after s).localCost v
  have r2 : ∀ᵐ ω ∂P, energy a (rootCost w) ω v < ∞ := by
    simpa only [energy,rootCost_sq,spent,w] using (hj.after s).localCost v
  let B := fun n : ℕ => {ω | ‖X s ω‖ ≤ (n:ℝ) ∧ ‖Y s ω‖ ≤ (n:ℝ)}
  have hb (n) : MeasurableSet[F s] (B n) := by
    let : MeasurableSpace Ω := F s
    exact (measurableSet_le hx.norm measurable_const).inter (measurableSet_le hy.norm measurable_const)
  have pos : ∀ᵐ ω ∂P, ∀ t ∈ Icc s v, 0 ≤ X t ω * Y t ω :=
    hn.mono fun _ h t ht => mul_nonneg (h t ht).1 (h t ht).2
  refine ⟨pos,from_masks (Z:=X*Y) hsv (hx.mul hy) pos (τ:=ρ)
    (fun n => (hσ n).max_const s) ?_ (fun _ _ => le_max_right ..) ?_ hb ?_ ?_ ?_⟩
  · intro i j hij ω
    exact max_le_max (WithTop.coe_le_coe.mpr
      (min_le_min (mono_crossing a (rootCost u) hij ω) (mono_crossing a (rootCost w) hij ω))) le_rfl
  · filter_upwards [reaches r1,reaches r2] with ω h k
    filter_upwards [h,k] with n h1 h2
    exact le_max_of_le_left (WithTop.coe_le_coe.mpr (le_min h1 h2))
  · intro i j hij ω hw
    exact ⟨hw.1.trans (Nat.cast_le.mpr hij),hw.2.trans (Nat.cast_le.mpr hij)⟩
  · intro ω
    obtain ⟨n,hn'⟩ := exists_nat_gt (max ‖X s ω‖ ‖Y s ω‖)
    filter_upwards [eventually_ge_atTop n] with k hk
    exact max_le_iff.mp (hn'.le.trans (Nat.cast_le.mpr hk))
  intro n
  have hzero (k : Ω × Point → ℝ) (z : Ω × Point) (hz : z.2.1 ≤ s) :
      (futureSet s univ).indicator k z = 0 :=
    indicator_of_notMem (show z ∉ futureSet s (univ : Set Ω) from fun h => hz.not_gt h.1) k
  have h0 (k : Ω × Point → ℝ) (ω) (z : Point) (hz : z.1 = 0) :
      (futureSet s univ).indicator k (ω,z) = 0 :=
    hzero k (ω,z) (show z.1 ≤ s from hz.trans_le bot_le)
  have h1 := stop_integral p (hi.after s).isIntegral (h0 f) (τ n)
  have h2 := stop_integral q (hj.after s).isIntegral (h0 g) (τ n)
  have ha : ∀ᵐ ω ∂P, ∀ t ∈ Icc s v,
      0 ≤ stoppedProcess X (ρ n) t ω ∧ 0 ≤ stoppedProcess Y (ρ n) t ω := by
    filter_upwards [hn] with ω hw t ht
    apply hw
    let r := min (t : WithTop ℝ≥0) (ρ n ω)
    have hr : r ≠ ⊤ := ((min_le_left ..).trans_lt (WithTop.coe_lt_top t)).ne
    change r.untopA ∈ Icc s v
    exact ⟨(WithTop.le_untopA_iff hr).mpr (le_min (WithTop.coe_le_coe.mpr ht.1)
      (le_max_right ..)),(WithTop.untopA_le_iff hr).mpr
      ((min_le_left ..).trans (WithTop.coe_le_coe.mpr ht.2))⟩
  have hzx (z : Ω × Point) (hz : z.2.1 ≤ s) : stopped (σ n) u z = 0 := by
    simp [stopped,indicator,show u z = 0 from hzero f z hz]
  have hzy (z : Ω × Point) (hz : z.2.1 ≤ s) : stopped (σ n) w z = 0 := by
    simp [stopped,indicator,show w z = 0 from hzero g z hz]
  have hxe (t) (ht : t ∈ Icc s v) := restart_stopped (P:=P) (σ:=σ n) (X:=X)
    (I:=fun r ω => I r ω - I (min s r) ω) (s:=s) (v:=v)
    (ex.mono fun ω h r hr => by simpa [min_eq_left hr.1] using h r hr)
    (fun _ => EventuallyEq.rfl) t ht
  have hye (t) (ht : t ∈ Icc s v) := restart_stopped (P:=P) (σ:=σ n) (X:=Y)
    (I:=fun r ω => J r ω - J (min s r) ω) (s:=s) (v:=v)
    (ey.mono fun ω h r hr => by simpa [min_eq_left hr.1] using h r hr)
    (fun _ => EventuallyEq.rfl) t ht
  obtain ⟨L⟩ := ledger_exists (X:=stoppedProcess X (ρ n)) (B n) (X s) (p.stopped (hσ n))
    h1 hzx (cost_cap a u n (τ n) (fun _ => min_le_left ..)) hxe
    (ha.mono fun _ h t ht => (h t ht).1)
  obtain ⟨R⟩ := ledger_exists (X:=stoppedProcess Y (ρ n)) (B n) (Y s) (q.stopped (hσ n))
    h2 hzy (cost_cap a w n (τ n) (fun _ => min_le_right ..)) hye
    (ha.mono fun _ h t ht => (h t ht).2)
  refine ledgers_product hsv (hb n) hx hy (fun _ h => h) ?_ L R
  filter_upwards [hd] with z h ht
  have hs : z ∈ futureSet s univ := ⟨ht.1,mem_univ _⟩
  by_cases hz : z ∈ untilSet (σ n)
  · simpa only [stopped,indicator_of_mem hz,u,w,indicator_of_mem hs] using h ht
  · unfold stopped
    rw [indicator_of_notMem hz,zero_mul]

end Group06.Disjoint
#print axioms Group06.Disjoint.disjoint_stable_product
end


-- Original deterministic spatial support condition for either noise
open MeasureTheory Set SheTheorem Unified.Stable
open scoped NNReal
noncomputable section
namespace Group06.Disjoint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {s v : ℝ≥0} {H K : ℝ≥0 → Ω → ℝ → ℝ}

/-- The deterministic support sets may depend on time. -/
def SeparatedOn (s v : ℝ≥0) (H K : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioc s v, ∃ A B : Set ℝ, Disjoint A B ∧
    ∀ ω y, (y ∉ A → H t ω y = 0) ∧ (y ∉ B → K t ω y = 0)

omit m in
theorem SeparatedOn.zero (h : SeparatedOn s v H K) {t : ℝ≥0} (ht : t ∈ Ioc s v)
    (ω : Ω) (y : ℝ) : H t ω y = 0 ∨ K t ω y = 0 := by
  obtain ⟨A,B,hd,hf⟩ := h t ht
  by_cases ha : y ∈ A
  · exact Or.inr ((hf ω y).2 (Set.disjoint_left.mp hd ha))
  · exact Or.inl ((hf ω y).1 ha)

theorem SeparatedOn.walsh (h : SeparatedOn s v H K) :
    ∀ᵐ z ∂(volume : Measure ℝ).prod (P.prod (volume : Measure ℝ)),
      z.1.toNNReal ∈ Ioc s v → zeroExtendField H z * zeroExtendField K z = 0 := by
  apply ae_of_all
  intro z ht
  unfold zeroExtendField
  split
  · exact mul_eq_zero.mpr (h.zero ht _ _)
  · exact zero_mul _

theorem SeparatedOn.stable (a : Index) (h : SeparatedOn s v H K) :
    ∀ᵐ z ∂P.prod (intensity a), z.2.1 ∈ Ioc s v →
      (H z.2.1 z.1 z.2.2.1 * max z.2.2.2 0) *
        (K z.2.1 z.1 z.2.2.1 * max z.2.2.2 0) = 0 := by
  apply ae_of_all
  intro z ht
  rcases h.zero ht z.1 z.2.2.1 with e|e <;> simp [e]

end Group06.Disjoint
#print axioms Group06.Disjoint.SeparatedOn.walsh
#print axioms Group06.Disjoint.SeparatedOn.stable
end
