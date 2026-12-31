import CriticalBridge
import Unified.BridgeDomain
import Unified.MildIdentities
import Unified.MildRestart

/- Exploratory local comparison. No new driver conventions. -/
open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal BoundedContinuousFunction
namespace CriticalGeometry

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {H K : ℝ≥0 → Ω → ℝ → ℝ}

theorem energyIntegralBound {S : Type*} [MeasurableSpace S] {ν : Measure S}
    {f g h : S → ℝ≥0∞} (i : Measurable f) (e : ∀ x, h x ≤ 2 * (f x + g x)) :
    (∫⁻ x, h x ∂ν) ≤ 2 * ((∫⁻ x, f x ∂ν) + ∫⁻ x, g x ∂ν) := by
  refine (lintegral_mono e).trans_eq ?_
  rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_left i]

theorem energyPointBound (x y : ℝ) :
    ‖(x-y)^2‖ₑ ≤ 2 * (‖x^2‖ₑ + ‖y^2‖ₑ) := by
  simp only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg (x-y)),abs_of_nonneg (sq_nonneg x),abs_of_nonneg (sq_nonneg y)]
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (x+y)])


theorem fieldEnergyMeas (p : PredictableField F H) (w : Ω) :
    Measurable fun q : ℝ × ℝ => ‖H q.1.toNNReal w q.2 ^ 2‖ₑ := by
    have hp : @Measurable (ℝ × ℝ) _ _ F.predictable (fun z => (z.1.toNNReal,w)) := ((measurable_real_toNNReal.comp (measurable_fst (β := ℝ))).prodMk
      (measurable_const (a := w))).mono le_rfl (predictable_le_ambient F)
    exact ((p.comp (hp.prodMk measurable_snd)).pow_const 2).eNorm

theorem sectionEnergyBound (p : PredictableField F H) (K : ℝ≥0 → Ω → ℝ → ℝ)
    (w : Ω) (s : ℝ) :
    spatialEnergy (H-K) w s ≤ 2 * (spatialEnergy H w s + spatialEnergy K w s) := by
  have m : Measurable (fun y => ‖H s.toNNReal w y ^ 2‖ₑ) := by
    have hp : @Measurable ℝ _ _ F.predictable (fun _ => (s.toNNReal,w)) := measurable_const
    exact ((p.comp (hp.prodMk measurable_id)).pow_const 2).eNorm
  simp only [spatialEnergy,Pi.sub_apply]
  exact energyIntegralBound m fun y => energyPointBound _ _

theorem localSquareSub (p : PredictableField F H) (hx : LocallySquareIntegrable P H)
    (hy : LocallySquareIntegrable P K) : LocallySquareIntegrable P (H-K) := by
  intro t
  filter_upwards [hx t, hy t] with w h k
  have sp : Measurable (spatialEnergy H w) :=
    (fieldEnergyMeas p w).lintegral_prod_right' (ν := volume)
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ∞)
    (ENNReal.add_ne_top.mpr ⟨h,k⟩))
  exact energyIntegralBound (ν := volume.restrict (Ioc (0:ℝ) t)) sp (sectionEnergyBound p K w)

variable [IsProbabilityMeasure P] {W : WhiteNoise P F}

theorem walshSubL2 (W : WhiteNoise P F) (p : PredictableField F H) (q : PredictableField F K)
    (hx : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume)))
    (hy : MemLp (zeroExtendField K) 2 (volume.prod (P.prod volume)))
    {L : ℝ≥0 → Ω → ℝ → ℝ} (e : L = H-K) (z : PredictableField F L)
    (hz : MemLp (zeroExtendField L) 2 (volume.prod (P.prod volume))) (t : ℝ≥0) :
    integralUpTo W z hz t = integralUpTo W p hx t - integralUpTo W q hy t := by
  subst L
  unfold integralUpTo predictableIntegral
  rw [← map_sub]
  apply congrArg (closureIntegral W)
  apply Subtype.ext
  change (timeWindow_memLp hz 0 t).toLp _ =
    (timeWindow_memLp hx 0 t).toLp _ - (timeWindow_memLp hy 0 t).toLp _
  rw [← MemLp.toLp_sub]
  apply MemLp.toLp_congr
  filter_upwards with x
  simp only [zeroExtendField,timeWindow,Pi.sub_apply]
  split_ifs <;> simp

variable [F.IsRightContinuous] [F.IsComplete P]

theorem walshLocalSub (W : WhiteNoise P F) (p : PredictableField F H) (q : PredictableField F K)
    (hx : LocallySquareIntegrable P H) (hy : LocallySquareIntegrable P K)
    (z : PredictableField F (H-K)) (t : ℝ≥0) :
    localIntegral W z (localSquareSub p hx hy) t =ᵐ[P]
      fun w => localIntegral W p hx t w - localIntegral W q hy t w := by
  let τ := fun n w => min (energyStop H n w) (energyStop K n w)
  have stop (n) : IsStoppingTime F (τ n) :=
    (p.isStoppingTime_energyStop n).min (q.isStoppingTime_energyStop n)
  have common (n) : ∀ᵐ w ∂P, (t : WithTop ℝ≥0) ≤ τ n w →
      localIntegral W z (localSquareSub p hx hy) t w =
        localIntegral W p hx t w - localIntegral W q hy t w := by
    have i : MemLp (zeroExtendField (stopField (τ n) H)) 2 (volume.prod (P.prod volume)) := by
      have h := stopField_memLp (stop n) (p.memLp_energyStop (P := P) n)
      rwa [stopField_stopField (show τ n ≤ energyStop H n from fun _ => min_le_left _ _)] at h
    have j : MemLp (zeroExtendField (stopField (τ n) K)) 2 (volume.prod (P.prod volume)) := by
      have h := stopField_memLp (stop n) (q.memLp_energyStop (P := P) n)
      rwa [stopField_stopField (show τ n ≤ energyStop K n from fun _ => min_le_right _ _)] at h
    have equality : stopField (τ n) (H-K) = stopField (τ n) H - stopField (τ n) K := by
      funext a w y
      simp only [stopField,Pi.sub_apply]
      split <;> simp
    have l : MemLp (zeroExtendField (stopField (τ n) (H-K))) 2 (volume.prod (P.prod volume)) := by
      have eq : zeroExtendField (stopField (τ n) (H-K)) =
          zeroExtendField (stopField (τ n) H) - zeroExtendField (stopField (τ n) K) := by
        funext x
        simp only [equality,zeroExtendField,Pi.sub_apply]
        split <;> simp
      rw [eq]
      exact i.sub j
    have add : integralUpTo W (z.stopField (stop n)) l t =
        integralUpTo W (p.stopField (stop n)) i t - integralUpTo W (q.stopField (stop n)) j t := by
      exact walshSubL2 W (p.stopField (stop n)) (q.stopField (stop n)) i j equality _ _ t
    filter_upwards [Gaussian.localIntegral_agrees_stop W p hx (stop n) i t,
      Gaussian.localIntegral_agrees_stop W q hy (stop n) j t,
      Gaussian.localIntegral_agrees_stop W z (localSquareSub p hx hy) (stop n) l t,
      Lp.coeFn_sub (integralUpTo W (p.stopField (stop n)) i t)
        (integralUpTo W (q.stopField (stop n)) j t)] with w ax ay az sub ht
    rw [ax ht,ay ht,az ht,add]
    exact sub
  filter_upwards [ae_all_iff.mpr common,(hx.isLocalizingSequence p).tendsto_top,
    (hy.isLocalizingSequence q).tendsto_top] with w hw ax ay
  obtain ⟨n,hn,kn⟩ := ((ax.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).and
    (ay.eventually (lt_mem_nhds (WithTop.coe_lt_top t)))).exists
  exact hw n (le_min hn.le kn.le)


open Unified.Mild Unified.HeatStart

variable {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    {γ α : ℝ} {a : Stable.Index} {D : Stable.MarkedPRM a P F}

/-- The original white noise, with its original filtration, acts on ONE signed field. -/
theorem gaussianDifference (hx : Gaussian.Solution W γ μ X u)
    (hy : Gaussian.Solution W γ μ Y v) (T : ℝ≥0) {r : ℝ} (hr : (T : ℝ) < r) (y : ℝ) :
    let f := onTime T (MildKernel.φ r y)
    let L := Gaussian.integrand γ u f - Gaussian.integrand γ v f
    ∃ (p : PredictableField F L) (h : LocallySquareIntegrable P L),
      ∀ᵐ w ∂P, evolve (X T w) (r-T) y - evolve (Y T w) (r-T) y =
        Real.sqrt 2 * localIntegral W p h T w := by
  obtain ⟨p,i,e⟩ := hx.smoothed T hr y
  obtain ⟨q,j,d⟩ := hy.smoothed T hr y
  have z : PredictableField F (Gaussian.integrand γ u (onTime T (MildKernel.φ r y)) -
      Gaussian.integrand γ v (onTime T (MildKernel.φ r y))) := Measurable.sub p q
  refine ⟨z,localSquareSub p i j,?_⟩
  filter_upwards [e,d,walshLocalSub W p q i j z T] with w ex ey eq
  rw [ex,ey,eq]
  ring

/-- Both compensated integrals are constructed against the same marked PRM. -/
theorem stableDifference (hx : Stable.LocalSolution D γ μ X u)
    (hy : Stable.LocalSolution D γ μ Y v) (T : ℝ≥0) {r : ℝ} (hr : (T : ℝ) < r) (y : ℝ) :
    let f := onTime T (MildKernel.φ r y)
    ∃ I, Stable.Compensated D (Stable.timeMarkField γ u f - Stable.timeMarkField γ v f) I ∧
      ∀ᵐ w ∂P, evolve (X T w) (r-T) y - evolve (Y T w) (r-T) y = I T w := by
  obtain ⟨I,i,e⟩ := hx.smoothed T hr y
  obtain ⟨J,j,d⟩ := hy.smoothed T hr y
  refine ⟨I-J,i.sub j,?_⟩
  filter_upwards [e,d] with w ex ey
  rw [ex,ey]
  exact add_sub_add_left_eq_sub _ _ _


theorem walshCutoff (W : WhiteNoise P F) (p : PredictableField F H)
    (i : LocallySquareIntegrable P H) {S T : ℝ≥0} (st : S ≤ T)
    (zero : ∀ q, S < q → ∀ w y, H q w y = 0) :
    localIntegral W p i T =ᵐ[P] localIntegral W p i S := by
  have aux (n) : ∀ᵐ w ∂P, (T : WithTop ℝ≥0) ≤ energyStop H n w →
      localIntegral W p i T w = localIntegral W p i S w := by
    have j := p.memLp_energyStop (P := P) n
    have τ := p.isStoppingTime_energyStop n
    have eq : integralUpTo W (p.stopField τ) j T = integralUpTo W (p.stopField τ) j S := by
      unfold integralUpTo
      congr 1
      funext q w y
      by_cases hq : S < q
      · simp only [timeWindow,stopField,zero q hq]; split_ifs <;> rfl
      have he : q ∈ Ioc 0 T ↔ q ∈ Ioc 0 S :=
        ⟨fun h => ⟨h.1,le_of_not_gt hq⟩,fun h => ⟨h.1,h.2.trans st⟩⟩
      simp [timeWindow,he]
    filter_upwards [Gaussian.localIntegral_agrees_stop W p i τ j T,
      Gaussian.localIntegral_agrees_stop W p i τ j S] with w x y hw
    rw [x hw,y ((WithTop.coe_le_coe.mpr st).trans hw),eq]
  filter_upwards [ae_all_iff.mpr aux,(i.isLocalizingSequence p).tendsto_top] with w hw h
  obtain ⟨n,hn⟩ := (h.eventually (lt_mem_nhds (WithTop.coe_lt_top T))).exists
  exact hw n hn.le

theorem stableCutoff {g : Ω × Stable.Point → ℝ} {I : ℝ≥0 → Ω → ℝ}
    (i : Stable.Compensated D g I) {S T : ℝ≥0} (st : S ≤ T)
    (zero : ∀ z : Ω × Stable.Point, S < z.2.1 → g z = 0) :
    I T =ᵐ[P] I S := by
  have k := i.after_stop (τ := fun _ => S) (isStoppingTime_const F S)
  have e : (Stable.later (fun _ : Ω => S)).indicator g = g-g := by
    funext z
    by_cases h : S < z.2.1
    · simp [indicator,Stable.later,h,zero z h]
    · simp [indicator,Stable.later,h]
  rw [e] at k
  filter_upwards [k.unique (i.sub i)] with w hw
  simpa only [min_eq_left st,Pi.sub_apply,sub_self,sub_eq_zero] using hw T

noncomputable def slabTest (S T : ℝ≥0) (r y : ℝ) :=
  onTime T (MildKernel.φ r y) - onTime S (MildKernel.φ r y)

theorem slabTest_eq {S T : ℝ≥0} (st : S ≤ T) (r y : ℝ) (z : ℝ≥0 × ℝ) :
    slabTest S T r y z =
    if z.1 ∈ Ioc S T then MildKernel.φ r y z.1 z.2 else 0 := by
  simp only [slabTest,Pi.sub_apply,onTime,indicator,mem_Ioc]
  have h : 0 ≤ S := bot_le
  split_ifs <;> grind

theorem gaussianSlab (hx : Gaussian.Solution W γ μ X u)
    (hy : Gaussian.Solution W γ μ Y v) {S T : ℝ≥0} (st : S ≤ T)
    {r : ℝ} (hr : (T : ℝ) < r) (y : ℝ) :
    let f := slabTest S T r y
    let L := Gaussian.integrand γ u f - Gaussian.integrand γ v f
    ∃ (p : PredictableField F L) (h : LocallySquareIntegrable P L),
      ∀ᵐ w ∂P, evolve (X T w) (r-T) y - evolve (Y T w) (r-T) y =
        evolve (X S w) (r-S) y - evolve (Y S w) (r-S) y +
          Real.sqrt 2 * localIntegral W p h T w := by
  let L (t) := Gaussian.integrand γ u (onTime t (MildKernel.φ r y)) -
    Gaussian.integrand γ v (onTime t (MildKernel.φ r y))
  obtain ⟨p,i,e⟩ := gaussianDifference hx hy T hr y
  obtain ⟨q,j,d⟩ := gaussianDifference hx hy S (lt_of_le_of_lt st hr) y
  have eq : Gaussian.integrand γ u (slabTest S T r y) -
      Gaussian.integrand γ v (slabTest S T r y) = L T - L S := by
    funext t w x
    simp only [slabTest,Gaussian.integrand,L,Pi.sub_apply]
    ring
  dsimp only
  rw [eq]
  have z : PredictableField F (L T - L S) := Measurable.sub p q
  have cut : localIntegral W q j T =ᵐ[P] localIntegral W q j S := by
    apply walshCutoff W q j st
    intro t ht w x
    simp [Gaussian.integrand,onTime,indicator,not_le.mpr ht]
  refine ⟨z,localSquareSub p i j,?_⟩
  filter_upwards [e,d,walshLocalSub W p q i j z T,cut] with w ex ey ed ec
  rw [ex,ey,ed,ec]
  ring

theorem stableSlab (hx : Stable.LocalSolution D γ μ X u)
    (hy : Stable.LocalSolution D γ μ Y v) {S T : ℝ≥0} (st : S ≤ T)
    {r : ℝ} (hr : (T : ℝ) < r) (y : ℝ) :
    let f := slabTest S T r y
    ∃ I, Stable.Compensated D (Stable.timeMarkField γ u f - Stable.timeMarkField γ v f) I ∧
      ∀ᵐ w ∂P, evolve (X T w) (r-T) y - evolve (Y T w) (r-T) y =
        evolve (X S w) (r-S) y - evolve (Y S w) (r-S) y + I T w := by
  let L (t) := Stable.timeMarkField γ u (onTime t (MildKernel.φ r y)) -
    Stable.timeMarkField γ v (onTime t (MildKernel.φ r y))
  obtain ⟨I,i,e⟩ := stableDifference hx hy T hr y
  obtain ⟨J,j,d⟩ := stableDifference hx hy S (lt_of_le_of_lt st hr) y
  have eq : Stable.timeMarkField γ u (slabTest S T r y) -
      Stable.timeMarkField γ v (slabTest S T r y) = L T - L S := by
    funext z
    simp only [slabTest,Stable.timeMarkField,L,Pi.sub_apply]
    ring
  have cut : J T =ᵐ[P] J S := by
    apply stableCutoff j st
    intro z hz
    simp [Stable.timeMarkField,onTime,indicator,not_le.mpr hz]
  refine ⟨I-J,eq.symm ▸ i.sub j,?_⟩
  filter_upwards [e,d,cut] with w ex ey ec
  rw [ex,ey]
  simp [ec]


/-- Physical-coordinate pullback of the normalized fields.
The same filtration is used for all three predictable factors. -/
noncomputable def height (h k : ℝ) (u : Paths.Field Ω) (s : ℝ≥0) (w : Ω) (y : ℝ) :=
  h ^ (-k) * (u s w y : ℝ)

noncomputable def multiplier (h k γ b : ℝ) (u v : Paths.Field Ω)
    (s : ℝ≥0) (w : Ω) (y : ℝ) :=
  truncatedSlope γ b (height h k u s w y) (height h k v s w y)

noncomputable def remainderField (h k γ b : ℝ) (u v : Paths.Field Ω)
    (s : ℝ≥0) (w : Ω) (y : ℝ) :=
  height h k u s w y ^ γ - height h k v s w y ^ γ -
    multiplier h k γ b u v s w y * (height h k u s w y - height h k v s w y)

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
theorem splitPredictable (pu : Paths.PredictableField F.predictable u)
    (pv : Paths.PredictableField F.predictable v) (h k γ b : ℝ) :
    PredictableField F (height h k u - height h k v) ∧
    PredictableField F (multiplier h k γ b u v) ∧
    PredictableField F (remainderField h k γ b u v) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have x : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => height h k u z.1.1 z.1.2 z.2) :=
    measurable_const.mul (NNReal.continuous_coe.measurable.comp pu)
  have y : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => height h k v z.1.1 z.1.2 z.2) :=
    measurable_const.mul (NNReal.continuous_coe.measurable.comp pv)
  have p := (x.pow_const γ).sub (y.pow_const γ)
  have q := (measurable_const (a := b)).min (p.div (x.sub y))
  exact ⟨x.sub y,q,p.sub (q.mul (x.sub y))⟩

omit m in
theorem splitCoefficient {h b : ℝ} (hh : 0 < h) (hb : 0 < b) (hg : 0 < γ)
    (hg' : γ < 1) (k : ℝ) (u v : Paths.Field Ω) (t : ℝ≥0) (w : Ω) (y : ℝ) :
    let U := height h k u t w y
    let V := height h k v t w y
    let B := multiplier h k γ b u v t w y
    let R := remainderField h k γ b u v t w y
    0 ≤ B ∧ B ≤ b ∧
      |R| ≤ (if 0 < max U V ∧ max U V ≤ b^(-1/(1-γ)) then |U-V|^γ else 0) ∧
      (u t w y : ℝ)^γ - (v t w y : ℝ)^γ = h^(k*γ) * (B * (U-V) + R) := by
  obtain ⟨i,j,d⟩ := truncatedResidual (x := height h k u t w y)
    (y := height h k v t w y) (by unfold height; positivity) (by unfold height; positivity) hb hg hg'
  refine ⟨i,j,d,?_⟩
  dsimp only [remainderField]
  rw [add_sub_cancel]
  unfold height
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hh.le,neg_mul,Real.rpow_neg hh.le]
  field_simp

end CriticalGeometry
