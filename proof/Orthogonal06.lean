import Unified.TailInterface

/-! Orthogonality of increments on each *past event*, for two predictable
fields using the same actual isometric stochastic integral. -/
open MeasureTheory Filter Set SheTheorem Unified.Stable
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Group06.Disjoint

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {s v : ℝ≥0} {M N : ℝ≥0 → Ω → ℝ}

structure SquarePair (P : Measure Ω) (F : Filtration ℝ≥0 m) (s v : ℝ≥0)
    (M N : ℝ≥0 → Ω → ℝ) : Prop where
  lm : Martingale M F P
  rm : Martingale N F P
  lp : ∀ t, MemLp (M t) 2 P
  rp : ∀ t, MemLp (N t) 2 P
  cross : ∀ r t, s ≤ r → r ≤ t → t ≤ v → P[M t * N t | F r] =ᵐ[P] M r * N r

omit [IsProbabilityMeasure P] in
private theorem orthogonal {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {U : Submodule ℝ (Lp ℝ 2 μ)} (J : U →ₗᵢ[ℝ] Lp ℝ 2 P) (x y : U)
    (hz : ∀ᵐ z ∂μ, (x.val : A → ℝ) z * (y.val : A → ℝ) z = 0)
    {u w : Ω → ℝ} (hx : (J x : Ω → ℝ) =ᵐ[P] u) (hy : (J y : Ω → ℝ) =ᵐ[P] w) :
    (∫ ω, u ω * w ω ∂P) = 0 := by
  have h := J.inner_map_map x y
  rw [Submodule.coe_inner,L2.inner_def,L2.inner_def] at h
  simp only [Real.inner_apply] at h
  refine (integral_congr_ae (hx.mul hy).symm).trans (h.trans ?_)
  rw [integral_congr_ae
    (show (fun z => x.val z * y.val z) =ᵐ[μ] fun _ => (0 : ℝ) from hz),integral_zero]

private theorem of_increment (hm : Martingale M F P) (hn : Martingale N F P)
    (hx : ∀ t, MemLp (M t) 2 P) (hy : ∀ t, MemLp (N t) 2 P)
    (hz : ∀ r t, s ≤ r → r ≤ t → t ≤ v → ∀ A, MeasurableSet[F r] A →
      (∫ ω, A.indicator (M t - M r) ω * N t ω ∂P) = 0) :
    SquarePair P F s v M N := by
  refine ⟨hm,hn,hx,hy,?_⟩
  intro r t hsr hrt htv
  have hi := ((hx t).sub (hx r)).integrable_mul (hy t)
  have he : P[(M t - M r) * N t | F r] =ᵐ[P] 0 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le r) hi
      (fun _ _ _ => (integrable_const (0:ℝ)).integrableOn) ?_ stronglyMeasurable_zero.aestronglyMeasurable).symm
    intro A hA _
    change (∫ _ in A, (0:ℝ) ∂P) = _
    rw [integral_zero,← integral_indicator (F.le _ _ hA)]
    refine (hz r t hsr hrt htv A hA).symm.trans (integral_congr_ae (.of_forall fun ω => ?_))
    by_cases h : ω ∈ A <;> simp [indicator,h]
  rw [sub_mul] at he
  have hj := (hx r).integrable_mul (hy t)
  filter_upwards [he,condExp_sub ((hx t).integrable_mul (hy t)) hj (F r),
    condExp_mul_of_stronglyMeasurable_left (hm.1 r) hj (hn.integrable t),hn.2 hrt]
    with ω h h' h'' hn'
  rw [h',Pi.sub_apply,h'',Pi.mul_apply,hn'] at h
  exact sub_eq_zero.mp h

theorem walsh_pair (W : WhiteNoise P F) {H K : ℝ≥0 → Ω → ℝ → ℝ}
    (hp : PredictableField F H) (hq : PredictableField F K)
    (hi : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume)))
    (hj : MemLp (zeroExtendField K) 2 (volume.prod (P.prod volume)))
    (hd : ∀ᵐ z ∂(volume : Measure ℝ).prod (P.prod (volume : Measure ℝ)),
       z.1.toNNReal ∈ Ioc s v → zeroExtendField H z * zeroExtendField K z = 0) :
    SquarePair P F s v (integralProcess W hp hi) (integralProcess W hq hj) := by
  refine of_increment (integralProcess_martingale W hp hi) (integralProcess_martingale W hq hj)
    (fun t => MemLp.ae_eq (integralProcess_ae W hp hi t) (Lp.memLp _))
    (fun t => MemLp.ae_eq (integralProcess_ae W hq hj t) (Lp.memLp _)) ?_
  intro r t hsr hrt htv A hA
  obtain ⟨x,hx,he⟩ := integralUpTo_event W hp hi hrt hA
  let y : (elementarySubspace P F).topologicalClosure :=
    ⟨_,(hq.timeWindow 0 t).mem_closure (timeWindow_memLp hj 0 t)⟩
  refine orthogonal (closureIntegral W) x y ?_
    (he.trans ((integralProcess_ae W hp hi t).sub (integralProcess_ae W hp hi r)).indicator)
    (integralProcess_ae W hq hj t)
  have hy : (y.val : ℝ × Ω × ℝ → ℝ) =ᵐ[volume.prod (P.prod volume)]
      zeroExtendField (timeWindow 0 t K) := (timeWindow_memLp hj 0 t).coeFn_toLp
  filter_upwards [hx,hy,hd] with z h k d
  rw [h,k]
  by_cases hrt' : z.1.toNNReal ∈ Ioc r t
  · have h0t : z.1.toNNReal ∈ Ioc 0 t := ⟨bot_le.trans_lt hrt'.1,hrt'.2⟩
    have h0 := d ⟨hsr.trans_lt hrt'.1,hrt'.2.trans htv⟩
    by_cases hA' : z.2.1 ∈ A
    · simpa [indicator,hA',zeroExtendField,timeWindow,hrt',h0t] using h0
    · simp [indicator,hA']
  · simp [indicator,zeroExtendField,timeWindow,hrt']

theorem marked_pair {a : Index} (D : MarkedPRM a P F) {f g : Ω × Point → ℝ}
    (hp : MarkedPredictable F f) (hq : MarkedPredictable F g)
    (hi : MemLp f 2 (P.prod (intensity a))) (hj : MemLp g 2 (P.prod (intensity a)))
    (hd : ∀ᵐ z ∂P.prod (intensity a), z.2.1 ∈ Ioc s v → f z * g z = 0) :
    SquarePair P F s v (D.process hp hi) (D.process hq hj) := by
  refine of_increment (D.process_martingale hp hi) (D.process_martingale hq hj)
    (fun t => MemLp.ae_eq (D.process_ae hp hi t).symm (Lp.memLp _))
    (fun t => MemLp.ae_eq (D.process_ae hq hj t).symm (Lp.memLp _)) ?_
  intro r t hsr hrt htv A hA
  have ht := isStoppingTime_const F t
  have ht' := stopped_memLp ht hi
  have hx := ht'.indicator (futureSet_meas hA).nullMeasurableSet
  have hy := stopped_memLp ht hj
  let x : (elementary a P F).topologicalClosure :=
    ⟨_,((hp.stopped ht).futureSet hA).mem_closure hx⟩
  let y : (elementary a P F).topologicalClosure := ⟨_,(hq.stopped ht).mem_closure hy⟩
  have he := D.integral_future_event (hp.stopped ht) ht' hA
  have hr : D.process (hp.stopped ht) ht' r =ᵐ[P] D.process hp hi r :=
    (D.process_stopped_agrees hp hi ht r).mono fun _ h => h (WithTop.coe_le_coe.mpr hrt)
  refine orthogonal D.integralL2 x y ?_
    (he.trans ((D.process_ae hp hi t).symm.sub hr).indicator) (D.process_ae hq hj t).symm
  filter_upwards [hx.coeFn_toLp,hy.coeFn_toLp,hd] with z h k d
  change (hx.toLp _ z) * (hy.toLp _ z) = 0
  rw [h,k]
  by_cases hf : z ∈ futureSet r A
  · rw [indicator_of_mem hf]
    by_cases hu : z ∈ untilSet (fun _ : Ω => (t : WithTop ℝ≥0))
    · simpa only [stopped,indicator_of_mem hu] using
        d ⟨hsr.trans_lt hf.1,(WithTop.coe_le_coe.mp hu.2).trans htv⟩
    · unfold stopped
      rw [indicator_of_notMem hu,zero_mul]
  · rw [indicator_of_notMem hf,zero_mul]

end Group06.Disjoint
#print axioms Group06.Disjoint.walsh_pair
#print axioms Group06.Disjoint.marked_pair
