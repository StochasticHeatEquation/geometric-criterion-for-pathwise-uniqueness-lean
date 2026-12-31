import CMDrift
import Actual.PullGrid
import Unified.RebaseWhiteGrid
import Unified.CoupleWhitePaths

/-! Approximation under the mean of P and its pushforward provides the same
elementary grid on both sides. No bounded likelihood ratio is needed. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight
namespace DotCM
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}

open SHEClosed.Actual.Inclusion Unified.Shift.WhiteTransport
variable {Q R : Measure Ω} [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
  {H : ℝ≥0 → Ω → ℝ → ℝ} {T : Ω → Ω} {φ : PlaneL} (W : WhiteNoise P F)

def mixture (P Q : Measure Ω) : Measure Ω := (2:ℝ≥0∞)⁻¹ • (P+Q)

instance mixture_prob (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (mixture P Q) := by
  refine ⟨?_⟩
  rw [mixture,Measure.smul_apply,Measure.add_apply,measure_univ,measure_univ,smul_eq_mul,
    one_add_one_eq_two,ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

theorem mixture_dom (P Q : Measure Ω) :
    P ≤ (2:ℝ≥0∞) • mixture P Q ∧ Q ≤ (2:ℝ≥0∞) • mixture P Q := by
  rw [mixture,smul_smul,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_smul]
  exact ⟨le_add_of_nonneg_right bot_le,le_add_of_nonneg_left bot_le⟩

def shrink (d : Q ≤ (2:ℝ≥0∞) • R) (a : GridRep R F) : GridRep Q F :=
  grid (show F ≤ F from le_rfl) (by norm_num : (2:ℝ≥0∞) < ∞) d a

theorem shrink_limit (d : Q ≤ (2:ℝ≥0∞) • R)
    {a : ℕ → GridRep R F} {f : ℝ × Ω × ℝ → ℝ}
    (hr : MemLp f 2 (fieldMeasure R)) (hq : MemLp f 2 (fieldMeasure Q))
    (ht : Tendsto (fun i => (a i).field) atTop (𝓝 (hr.toLp f))) :
    Tendsto (fun i => (shrink d (a i)).field) atTop (𝓝 (hq.toLp f)) := by
  have hc : (2:ℝ≥0∞) < ∞ := by norm_num
  unfold shrink
  simp_rw [← grid_field,← cast_class hc (field_dom d) hr hq]
  exact ((Lp.LpToLpOfMeasureLeSMul hc.ne (field_dom d)).continuous.tendsto _).comp ht

theorem grid_identity (d : P ≤ (2:ℝ≥0∞) • R) (e : Q ≤ (2:ℝ≥0∞) • R)
    (p : Retains Q F P F T) (ht : QuasiMeasurePreserving T P P)
    (he : ∀ A ω, W.value A (T ω) = W.value A ω + ⟪ind A,φ⟫) (a : GridRep R F) :
    ∀ᵐ ω ∂P, (shrink d a).value W (T ω) =
      (p.grid (shrink e a)).value W ω +
        correction φ ((p.grid (shrink e a)).grid.productField (p.grid (shrink e a)).data) ω := by
  let b := shrink d a
  let c := p.grid (shrink e a)
  have hb : ⇑(b.value W) =ᵐ[P] b.grid.integral b.data W :=
    (b.grid.memLp_integral b.data W).coeFn_toLp
  have hc : ⇑(c.value W) =ᵐ[P] c.grid.integral c.data W :=
    (c.grid.memLp_integral c.data W).coeFn_toLp
  filter_upwards [ht.ae hb,hc] with ω hw hw'
  change b.value W (T ω) = c.value W ω + correction φ (c.grid.productField c.data) ω
  rw [hw,hw',grid_correction φ c]
  simp only [b,c,shrink,Unified.Shift.WhiteTransport.grid,Retains.grid,Retains.slab,ElementaryGrid.integral,
    ElementarySlab.integral,blockIntegral,Function.comp_apply,he,mul_add,Finset.sum_add_distrib]
  rfl

omit [IsProbabilityMeasure P] in
theorem three_limits (ht : QuasiMeasurePreserving T P P)
    {X Y Z : ℕ → Ω → ℝ} {x y z : Ω → ℝ}
    (hx : TendstoInMeasure P X atTop x) (hy : TendstoInMeasure P Y atTop y)
    (hz : TendstoInMeasure P Z atTop z)
    (he : ∀ i, ∀ᵐ ω ∂P, X i (T ω) = Y i ω + Z i ω) :
    ∀ᵐ ω ∂P, x (T ω) = y ω + z ω := by
  obtain ⟨i,hi,hi'⟩ := hx.exists_seq_tendsto_ae
  obtain ⟨j,hj,hj'⟩ := (hy.comp hi.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨k,hk,hk'⟩ :=
    ((hz.comp hi.tendsto_atTop).comp hj.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [ht.ae hi',hj',hk',ae_all_iff.mpr he] with ω h1 h2 h3 h4
  apply tendsto_nhds_unique ((h1.comp hj.tendsto_atTop).comp hk.tendsto_atTop)
  exact ((h2.comp hk.tendsto_atTop).add h3).congr'
    (Eventually.of_forall fun n => (h4 (i (j (k n)))).symm)

theorem integral_shift (d : P ≤ (2:ℝ≥0∞) • R) (e : Q ≤ (2:ℝ≥0∞) • R)
    (p : Retains Q F P F T) (ht : QuasiMeasurePreserving T P P)
    (he : ∀ A ω, W.value A (T ω) = W.value A ω + ⟪ind A,φ⟫)
    (h : PredictableField F H)
    (hr : MemLp (zeroExtendField H) 2 (fieldMeasure R))
    (hp : MemLp (zeroExtendField H) 2 (fieldMeasure P))
    (hq : MemLp (zeroExtendField H) 2 (fieldMeasure Q)) :
    ∀ᵐ ω ∂P, predictableIntegral W h hp (T ω) =
      predictableIntegral W (p.realPred h) (hq.comp_measurePreserving p.product) ω +
        correction φ (zeroExtendField (realField T H)) ω := by
  have hu : hr.toLp _ ∈ closure (range (GridRep.field (P:=R) (F:=F))) := h.mem_closure hr
  obtain ⟨z,hz,hlim⟩ := mem_closure_iff_seq_limit.mp hu
  choose a ha using hz
  have h0 : Tendsto (fun i => (a i).field) atTop (𝓝 (hr.toLp _)) := by
    simpa only [ha] using hlim
  let b := fun i => shrink d (a i)
  let c := fun i => p.grid (shrink e (a i))
  have hb := shrink_limit d hr hp h0
  have hc := shrink_limit e hr hq h0
  have hk : MemLp (zeroExtendField (realField T H)) 2 (fieldMeasure P) :=
    hq.comp_measurePreserving p.product
  have hi := Lp.isometry_compMeasurePreserving (p:=2) (E:=ℝ) p.product
  have h1 : Tendsto (fun i => (c i).field) atTop (𝓝 (hk.toLp _)) := by
    unfold c
    simp_rw [← p.gridField]
    have hx := (hi.continuous.tendsto _).comp hc
    rw [Lp.toLp_compMeasurePreserving] at hx
    exact hx
  have hx := tendstoInMeasure_of_tendsto_Lp (grid_limit W (h.mem_closure hp) hb)
  have hy := tendstoInMeasure_of_tendsto_Lp (grid_limit W ((p.realPred h).mem_closure hk) h1)
  have hv := correction_limit φ
    (fun i => (c i).grid.field_memLp (c i).data) hk h1
  exact three_limits ht hx hy hv (fun i => grid_identity W d e p ht he (a i))

variable [F.IsRightContinuous] [F.IsComplete P]

theorem shift_local (ht : QuasiMeasurePreserving T P P) (hl : LocallySquareIntegrable P H) :
    LocallySquareIntegrable P (realField T H) :=
  fun t => ht.ae (hl t)

theorem stopped_shift (hm : Measurable T) (ht : QuasiMeasurePreserving T P P)
    (ha : ∀ t, @Measurable Ω Ω (F t) (F t) T)
    (he : ∀ A ω, W.value A (T ω) = W.value A ω + ⟪ind A,φ⟫)
    (h : PredictableField F H) (n : ℕ) (t : ℝ≥0) :
    let k := Unified.Couple.white_pred ha h
    let G := stopField (energyStop (realField T H) n) (realField T H)
    ∀ᵐ ω ∂P, integralUpTo W (h.stopField (h.isStoppingTime_energyStop n))
      (h.memLp_energyStop n) t (T ω) =
      integralUpTo W (k.stopField (k.isStoppingTime_energyStop n)) (k.memLp_energyStop n) t ω +
        correction φ (zeroExtendField (timeWindow 0 t G)) ω := by
  let Q := P.map T
  have : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    rw [show Q = P.map T from rfl,Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ]
  let p : Retains Q F P F T := ⟨⟨hm,rfl⟩,fun s => (ha s).comap_le⟩
  obtain ⟨d,e⟩ := mixture_dom P Q
  exact integral_shift W d e p ht he
    ((h.stopField (h.isStoppingTime_energyStop n)).timeWindow 0 t)
    (timeWindow_memLp (h.memLp_energyStop (P:=mixture P Q) n) 0 t)
    (timeWindow_memLp (h.memLp_energyStop (P:=P) n) 0 t)
    (timeWindow_memLp (h.memLp_energyStop (P:=Q) n) 0 t)

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
theorem remove_stop (H : ℝ≥0 → Ω → ℝ → ℝ) (τ : Ω → WithTop ℝ≥0) (φ : PlaneL)
    (ω : Ω) (t : ℝ≥0) (h : (t : WithTop ℝ≥0) ≤ τ ω) :
    directionIntegral φ (stopField τ H) ω t = directionIntegral φ H ω t := by
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  have hp := Real.toNNReal_pos.mpr hs.1
  have he := (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hs.2)).trans h
  simp only [stopField,ite_eq_left (And.intro hp he)]

/-- A filtered nonsingular map shifting the actual coordinates transports
the continuous local integral on one event, simultaneously for every time. -/
theorem local_shift (hm : Measurable T) (ht : QuasiMeasurePreserving T P P)
    (ha : ∀ t, @Measurable Ω Ω (F t) (F t) T)
    (he : ∀ A ω, W.value A (T ω) = W.value A ω + ⟪ind A,φ⟫)
    (h : PredictableField F H) (hl : LocallySquareIntegrable P H) :
    let k := Unified.Couple.white_pred ha h
    let l := shift_local ht hl
    ∀ᵐ ω ∂P, ∀ t, localIntegral W h hl t (T ω) =
      localIntegral W k l t ω + directionIntegral φ (realField T H) ω t := by
  let K := realField T H
  have k : PredictableField F K := Unified.Couple.white_pred ha h
  have l : LocallySquareIntegrable P K := shift_local ht hl
  let G := fun n => stopField (energyStop K n) K
  have hf (n : ℕ) := correction_window φ (k.memLp_energyStop (P:=P) n)
  let q := TopologicalSpace.denseSeq ℝ≥0
  have hw (n m i : ℕ) :
      ∀ᵐ ω ∂P, ((m:ℝ≥0) : WithTop ℝ≥0) ≤ energyStop K n ω →
        localIntegral W h hl (min (q i) m) (T ω) =
          localIntegral W k l (min (q i) m) ω +
            directionIntegral φ (G n) ω (min (q i) m) := by
    let t : ℝ≥0 := min (q i) m
    filter_upwards [ht.ae ((localIntegral_spec W h hl).1.2 n t),
      (localIntegral_spec W k l).1.2 n t,stopped_shift W hm ht ha he h n t,hf n]
      with ω hw hu hv hd hm'
    have ht' := (WithTop.coe_le_coe.mpr (min_le_right (q i) (m:ℝ≥0))).trans hm'
    have ht'' : (t : WithTop ℝ≥0) ≤ energyStop H n (T ω) := ht'
    exact (stoppedProcess_eq_of_le ht'').symm.trans (hw.trans (hv.trans
      (congrArg₂ (· + ·) (hu.symm.trans (stoppedProcess_eq_of_le ht')) (hd.2 t))))
  filter_upwards [(l.isLocalizingSequence k).tendsto_top,ae_all_iff.mpr hf,
      ae_all_iff.mpr fun n => ae_all_iff.mpr fun m => ae_all_iff.mpr (hw n m)]
    with ω hs hc hd t
  obtain ⟨m,hm'⟩ := exists_nat_ge t
  obtain ⟨n,hn⟩ := (hs.eventually (lt_mem_nhds (WithTop.coe_lt_top (m:ℝ≥0)))).exists
  have hb : Continuous (fun u : ℝ≥0 => min u (m:ℝ≥0)) := continuous_id.min continuous_const
  have hu := ((localIntegral_spec W h hl).1.1 (T ω)).comp hb
  have hv := (((localIntegral_spec W k l).1.1 ω).add (hc n).1).comp hb
  have heq := (TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer hu hv
    (funext fun i => hd n m i hn.le)
  have hy := congrFun heq t
  simp only [Function.comp_apply,min_eq_left hm'] at hy
  exact hy.trans (congrArg (localIntegral W k l t ω + ·)
    (remove_stop K (energyStop K n) φ ω t ((WithTop.coe_le_coe.mpr hm').trans hn.le)))

end DotCM

#print axioms DotCM.grid_identity
#print axioms DotCM.integral_shift
#print axioms DotCM.stopped_shift
#print axioms DotCM.local_shift
