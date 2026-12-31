import Unified.Local16.CausalMask14
import Unified.Local16.WeightedStopRestriction14
import Unified.BridgeDomain

noncomputable section
open MeasureTheory Set Filter SheTheorem Unified Unified.Conv
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace

namespace SHEG14.Restrict
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0} {τ : Ω → ℝ≥0} {w : Plane → ℝ}
    {H K U : ℝ≥0 → Ω → ℝ → Space}

def AEInput (P : Measure Ω) (T : ℝ≥0) (τ : Ω → ℝ≥0) (w : Plane → ℝ)
    (H K : ℝ≥0 → Ω → ℝ → Space) :=
  ∀ᵐ z : Ω × ℝ × ℝ ∂P.prod volume,
    let s := z.2.1.toNNReal
    s ∈ Ioc (0:ℝ≥0) T → ∀ᵐ x : Plane ∂volume, x ∈ strip T →
      (x.1 ≤ (s:ℝ) → H s z.1 z.2.2 x = 0) ∧
        K s z.1 z.2.2 x = if s ≤ τ z.1 then w x * H s z.1 z.2.2 x else 0

def Same (P : Measure Ω) (H K : ℝ≥0 → Ω → ℝ → Space) :=
  ∀ᵐ z : Ω × ℝ × ℝ ∂P.prod volume, H z.2.1.toNNReal z.1 z.2.2 = K z.2.1.toNNReal z.1 z.2.2

def repair (T : ℝ≥0) (τ : Ω → ℝ≥0) (w : Plane → ℝ)
    (H K U : ℝ≥0 → Ω → ℝ → Space) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  if s ∈ Ioc (0:ℝ≥0) T then Causal.fixAt T w s
    (0 < s ∧ (s : WithTop ℝ≥0) ≤ (τ ω : WithTop ℝ≥0)) (H s ω y) (K s ω y) (U s ω y)
  else U s ω y

theorem repair_same (h : AEInput P T τ w H K) (U : ℝ≥0 → Ω → ℝ → Space) :
    Same P U (repair T τ w H K U) := by
  unfold Same
  filter_upwards [h] with z hz
  unfold repair
  split_ifs with hs
  · symm
    apply Causal.fixAt_eq
    unfold Causal.Pair
    filter_upwards [hz hs] with x hx ht
    obtain ⟨h1,h2⟩ := hx ht
    refine ⟨h1,?_,?_⟩
    · intro hp
      exact h2.trans (if_pos (WithTop.coe_le_coe.mp hp.2))
    · intro hp
      exact h2.trans (if_neg fun he => hp ⟨hs.1,WithTop.coe_le_coe.mpr he⟩)
  rfl

theorem repair_match (T : ℝ≥0) (τ : Ω → ℝ≥0) (w : Plane → ℝ)
    (H K : ℝ≥0 → Ω → ℝ → Space) :
    Match T τ w (repair T τ w H K H) (repair T τ w H K K) := by
  intro s hs ht ω y
  let p := 0 < s ∧ (s : WithTop ℝ≥0) ≤ (τ ω : WithTop ℝ≥0)
  have h := Causal.fixAt_good T w s p (H s ω y) (K s ω y)
  unfold Causal.Pair at h
  simp only [repair,if_pos (show s ∈ Ioc (0:ℝ≥0) T from ⟨hs,ht⟩)]
  filter_upwards [h] with x hx he
  obtain ⟨h1,h2,h3⟩ := hx he
  refine ⟨h1,?_⟩
  split_ifs with hτ
  · exact h2 ⟨hs,WithTop.coe_le_coe.mpr hτ⟩
  · exact h3 fun hp => hτ (WithTop.coe_le_coe.mp hp.2)

theorem repair_pred [F.IsRightContinuous]
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hw : Measurable w) (hb : BoundedEarly T w)
    (p : Tail.Pred F H) (q : Tail.Pred F K) (r : Tail.Pred F U) :
    Tail.Pred F (repair T τ w H K U) := by
  have ad : Causal.Admissible T w := by
    intro d h hd
    obtain ⟨A,a⟩ := make_cut d w hw (hb d h hd)
    obtain ⟨B,b⟩ := make_cut d (fun _ => 1) measurable_const
      ⟨1,zero_le_one,fun _ _ => (abs_one : |(1:ℝ)| = 1).le⟩
    exact ⟨A,B,a,b⟩
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have htime : Measurable (fun z : ℝ≥0 × Ω => z.1) := by
    apply measurable_of_Ioi
    intro u
    convert measurableSet_predictable_Ioi_prod (𝓕:=F) (i:=u) MeasurableSet.univ using 1
    ext z
    simp
  have hproj := @measurable_fst (ℝ≥0 × Ω) ℝ F.predictable (inferInstance : MeasurableSpace ℝ)
  have hs : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => z.1.1) := htime.comp hproj
  have hE := hproj (predictable_stochasticInterval hτ)
  have hI := hs (show MeasurableSet (Ioc (0 : ℝ≥0) T) from measurableSet_Ioc)
  exact Measurable.ite hI (Causal.fixAt_meas ad p q r hs hE) r

theorem repair_both [F.IsRightContinuous]
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hw : Measurable w) (hb : BoundedEarly T w)
    (p : Tail.Pred F H) (q : Tail.Pred F K) (h : AEInput P T τ w H K) :
    ∃ H' K', Tail.Pred F H' ∧ Tail.Pred F K' ∧
      Same P H H' ∧ Same P K K' ∧ Match T τ w H' K' :=
  ⟨_,_,repair_pred hτ hw hb p q p,repair_pred hτ hw hb p q q,
    repair_same h H,repair_same h K,repair_match T τ w H K⟩

theorem Same.clock {a : ℝ} (h : Same P H K) (T : ℝ≥0) :
    Tail.clock a 0 T H =ᵐ[P] Tail.clock a 0 T K := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with ω hw
  unfold Tail.clock
  refine lintegral_congr_ae ?_
  change ∀ᵐ z : ℝ × ℝ ∂(volume : Measure ℝ).prod volume,
    H z.1.toNNReal ω z.2 = K z.1.toNNReal ω z.2 at hw
  filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hw)] with s hs
  refine lintegral_congr_ae ?_
  filter_upwards [hs] with y hy
  exact congrArg (fun f : Space => ‖f‖ₑ ^ a) hy

variable {ι κ : Type*} {b : HilbertBasis ι ℝ Space} {e : HilbertBasis κ ℝ Space}
    {W : WhiteNoise P F} {α : Stable.Index} {L : Stable.MarkedPRM α P F}
    {M N : ℝ≥0 → Ω → Space} {D D' u : Ω → Space}

theorem Same.swap (h : Same P H K) :
    ∀ᵐ z : ℝ × Ω × ℝ ∂(volume : Measure ℝ).prod (P.prod volume),
      H z.1.toNNReal z.2.1 z.2.2 = K z.1.toNNReal z.2.1 z.2.2 := by
  have h₁ := measurePreserving_prodAssoc (volume : Measure ℝ) P (volume : Measure ℝ)
  have h₂ := measurePreserving_prodAssoc P (volume : Measure ℝ) (volume : Measure ℝ)
  have h₃ := (Measure.measurePreserving_swap (μ:=(volume : Measure ℝ)) (ν:=P)).prod
    (MeasurePreserving.id (volume : Measure ℝ))
  have hp := h₂.comp (h₃.comp (MeasurePreserving.symm _ h₁))
  exact hp.quasiMeasurePreserving.ae h

theorem Same.marked (p : Tail.Pred F H) (q : Tail.Pred F K) (h : Same P H K) (α : Stable.Index) :
    ∀ᵐ z : Ω × Stable.Point ∂P.prod (Stable.intensity α),
      H z.2.1 z.1 z.2.2.1 = K z.2.1 z.1 z.2.2.1 := by
  let f := fun z : Ω × Stable.Point => (z.1,((z.2.1:ℝ),z.2.2.1))
  have hf : Measurable f := by unfold f; fun_prop
  have hm : MeasurableSet {z : Ω × Stable.Point |
      H z.2.1 z.1 z.2.2.1 = K z.2.1 z.1 z.2.2.1} := by
    simpa only [Function.comp_def,f,Real.toNNReal_coe] using
      measurableSet_eq_fun (p.meas.comp hf) (q.meas.comp hf)
  rw [Measure.ae_prod_iff_ae_ae hm]
  filter_upwards [Measure.ae_ae_of_ae_prod h] with ω hw
  have emb := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  let dt := (volume : Measure ℝ).comap NNReal.toReal
  have hdt : QuasiMeasurePreserving NNReal.toReal dt volume :=
    ⟨emb.measurable.aemeasurable,by
      unfold dt
      rw [emb.map_comap]
      exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self⟩
  have hm' : Measurable (fun p : Stable.Point => (ω,p)) := measurable_const.prodMk measurable_id
  have hsec : MeasurableSet {z : Stable.Point | H z.1 ω z.2.1 = K z.1 ω z.2.1} :=
    hm' hm
  change ∀ᵐ z : Stable.Point ∂dt.prod ((volume : Measure ℝ).prod (Stable.marks α)),
    H z.1 ω z.2.1 = K z.1 ω z.2.1
  refine (Measure.ae_prod_iff_ae_ae (μ := dt)
    (ν := (volume : Measure ℝ).prod (Stable.marks α))
    (p := fun z : Stable.Point => H z.1 ω z.2.1 = K z.1 ω z.2.1) hsec).mpr ?_
  change ∀ᵐ z : ℝ × ℝ ∂(volume : Measure ℝ).prod volume,
    H z.1.toNNReal ω z.2 = K z.1.toNNReal ω z.2 at hw
  filter_upwards [hdt.ae (Measure.ae_ae_of_ae_prod hw)] with s hs
  have h' : ∀ᵐ y : ℝ ∂volume, H s ω y = K s ω y := by
    simpa only [Real.toNNReal_coe] using hs
  exact (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure ℝ)) (ν := Stable.marks α)).ae h'

variable [F.IsRightContinuous] [F.IsComplete P]

theorem Same.jump (p : Tail.Pred F H) (q : Tail.Pred F K) (h : Same P H K)
    (hf : ∀ᵐ ω ∂P, Tail.clock α.val 0 T K ω ≠ ∞)
    (j : Tail.Jump b L H 0 T univ M) : Tail.Jump b L K 0 T univ M := by
  refine ⟨j.1,j.2.1,fun i => ?_⟩
  have hp := zero_lt_one.trans α.property.1
  have hfin : ∀ᵐ ω ∂P, Stable.amplitudeClock α
      (fun ω s y => Tail.component b K i s ω y) 0 T ω < ∞ := by
    filter_upwards [hf] with ω hw
    rw [Stable.amplitudeClock_eq]
    exact (Tail.clock_mono hp.le (Tail.component_le b i) 0 T ω).trans_lt
      (lt_top_iff_ne_top.mpr hw)
  obtain ⟨I,hI,_⟩ := L.exists_slice (H:=fun ω s y => Tail.component b K i s ω y)
    (Tail.component_pred b q i) MeasurableSet.univ hfin
  apply (j.2.2 i).congr_field hI.predictable
  filter_upwards [h.marked p q α] with z hz
  by_cases hz' : z.2.1 ∈ Ioc 0 T <;>
    simp [Stable.markedSlice,Set.mem_preimage,hz',Tail.component,hz]

theorem local_congr_ae (W : WhiteNoise P F) {A B : ℝ≥0 → Ω → ℝ → ℝ}
    (p : PredictableField F A) (q : PredictableField F B)
    (hf : LocallySquareIntegrable P A) (kf : LocallySquareIntegrable P B)
    (eq : ∀ᵐ z : ℝ × Ω × ℝ ∂(volume : Measure ℝ).prod (P.prod volume),
      A z.1.toNNReal z.2.1 z.2.2 = B z.1.toNNReal z.2.1 z.2.2) :
    ∀ᵐ ω ∂P, ∀ t, localIntegral W p hf t ω = localIntegral W q kf t ω := by
  let σ := fun n => energyStop A n ⊓ energyStop B n
  have hs (n) : IsStoppingTime F (σ n) := by
    intro t
    simp only [σ,Pi.inf_apply,inf_le_iff]
    exact (p.isStoppingTime_energyStop n t).union (q.isStoppingTime_energyStop n t)
  have hA (n) : MemLp (zeroExtendField (stopField (σ n) A)) 2
      (volume.prod (P.prod volume)) := by
    rw [← stopField_stopField (H:=A) (σ:=σ n) (τ:=energyStop A n) inf_le_left]
    exact stopField_memLp (hs n) (p.memLp_energyStop n)
  have hB (n) : MemLp (zeroExtendField (stopField (σ n) B)) 2
      (volume.prod (P.prod volume)) := by
    rw [← stopField_stopField (H:=B) (σ:=σ n) (τ:=energyStop B n) inf_le_right]
    exact stopField_memLp (hs n) (q.memLp_energyStop n)
  have he (n t) : integralUpTo W (p.stopField (hs n)) (hA n) t =
      integralUpTo W (q.stopField (hs n)) (hB n) t := by
    unfold integralUpTo predictableIntegral
    apply congrArg (closureIntegral W)
    apply Subtype.ext
    apply Lp.ext
    refine (timeWindow_memLp (hA n) 0 t).coeFn_toLp.trans
      (EventuallyEq.trans ?_ (timeWindow_memLp (hB n) 0 t).coeFn_toLp.symm)
    filter_upwards [eq] with z hz
    simp only [zeroExtendField,timeWindow,stopField,hz]
  have heq (t : ℝ≥0) : ∀ᵐ ω ∂P, localIntegral W p hf t ω = localIntegral W q kf t ω := by
    filter_upwards [(hf.isLocalizingSequence p).tendsto_top,(kf.isLocalizingSequence q).tendsto_top,
      ae_all_iff.mpr fun n => Gaussian.localIntegral_agrees_stop W p hf (hs n) (hA n) t,
      ae_all_iff.mpr fun n => Gaussian.localIntegral_agrees_stop W q kf (hs n) (hB n) t]
      with ω hx hy ea eb
    obtain ⟨n,ha,hb⟩ := ((hx.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).and
      (hy.eventually (lt_mem_nhds (WithTop.coe_lt_top t)))).exists
    have hle : (t : WithTop ℝ≥0) ≤ σ n ω := le_inf ha.le hb.le
    rw [ea n hle,eb n hle,he n t]
  filter_upwards [ae_all_iff.mpr fun i => heq (TopologicalSpace.denseSeq ℝ≥0 i)] with ω h
  exact congrFun ((TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer
    ((localIntegral_spec W p hf).1.1 ω) ((localIntegral_spec W q kf).1.1 ω) (funext h))

theorem Same.walsh [Countable ι] {p : Tail.Pred F H} {q : Tail.Pred F K}
    {hf : ∀ᵐ ω ∂P, Tail.clock 2 0 T H ω ≠ ∞}
    (h : Same P H K) (kf : ∀ᵐ ω ∂P, Tail.clock 2 0 T K ω ≠ ∞)
    (j : Tail.Walsh W b p hf M) : Tail.Walsh W b q kf M := by
  have he (i : ι) : ∀ᵐ ω ∂P, ∀ t,
      Tail.gaussCoord W b p hf i t ω = Tail.gaussCoord W b q kf i t ω := by
    have hc := local_congr_ae W ((Tail.component_pred b p i).timeWindow 0 T)
      ((Tail.component_pred b q i).timeWindow 0 T) (Tail.gaussCoord_local b hf i)
      (Tail.gaussCoord_local b kf i) (by
        filter_upwards [h.swap] with z hz
        simp only [timeWindow,Tail.component,hz])
    filter_upwards [hc] with ω hh t
    exact congrArg (Real.sqrt 2 * ·) (hh t)
  refine ⟨j.1,j.2.1,?_⟩
  filter_upwards [j.2.2,ae_all_iff.mpr he] with ω h1 h2 i t
  exact (h1 i t).trans (h2 i t)

theorem Same.finite (h : Same P H K) {a : ℝ}
    (hf : ∀ᵐ ω ∂P, Tail.clock a 0 T H ω ≠ ∞) : ∀ᵐ ω ∂P, Tail.clock a 0 T K ω ≠ ∞ := by
  filter_upwards [h.clock (a:=a) T,hf] with ω he hω
  exact he ▸ hω

theorem walsh_ae [Countable ι] [Countable κ]
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (ht : ∀ᵐ ω ∂P, τ ω ≤ T) (hw : Measurable w) (hb : BoundedEarly T w)
    (start : Start P T w D D' u M) (hm : AEInput P T τ w H K)
    {p : Tail.Pred F H} {q : Tail.Pred F K}
    {hf : ∀ᵐ ω ∂P, Tail.clock 2 0 T H ω ≠ ∞}
    {kf : ∀ᵐ ω ∂P, Tail.clock 2 0 T K ω ≠ ∞}
    (j : Tail.Walsh W b p hf M) (l : Tail.Walsh W e q kf N) :
    ∀ᵐ ω ∂P, Before τ w u (fun ξ => D' ξ + N T ξ) ω := by
  obtain ⟨H',K',p',q',eh,ek,hm'⟩ := repair_both hτ hw hb p q hm
  exact walsh hτ ht hw hb start hm'
    (eh.walsh (q:=p') (eh.finite hf) j) (ek.walsh (q:=q') (ek.finite kf) l)

theorem jump_ae (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (ht : ∀ᵐ ω ∂P, τ ω ≤ T) (hw : Measurable w) (hb : BoundedEarly T w)
    (start : Start P T w D D' u M) (hm : AEInput P T τ w H K)
    (p : Tail.Pred F H) (q : Tail.Pred F K)
    (hf : ∀ᵐ ω ∂P, Tail.clock α.val 0 T H ω ≠ ∞)
    (kf : ∀ᵐ ω ∂P, Tail.clock α.val 0 T K ω ≠ ∞)
    (j : Tail.Jump b L H 0 T univ M) (l : Tail.Jump e L K 0 T univ N) :
    ∀ᵐ ω ∂P, Before τ w u (fun ξ => D' ξ + N T ξ) ω := by
  obtain ⟨H',K',p',q',eh,ek,hm'⟩ := repair_both hτ hw hb p q hm
  exact jump ht hw hb start hm' p' (eh.finite hf) q' (ek.finite kf)
    (eh.jump p p' (eh.finite hf) j) (ek.jump q q' (ek.finite kf) l)

end SHEG14.Restrict
