import HitDetector

/- Deterministic terminal states are read in the preterminal sigma field
via countably many continuous coordinates and a measurable inverse. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Stable
  SHEClosed.Actual SHEClosed.Joint TopologicalSpace
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

local notation "FM" => FiniteMeasure ℝ
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {T s : ℝ}
    {v : Ω → ℝ → ℝ≥0}

theorem dyadicApproach (ht : 0 < T) :
    Tendsto (fun n => (T-halfScale T n).toNNReal) atTop (𝓝[<] T.toNNReal) := by
  have z := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (T/2)
  rw [mul_zero] at z
  have h : Tendsto (halfScale T) atTop (𝓝 0) := z.congr (fun n => by
    unfold halfScale
    rw [pow_succ,div_pow,one_pow]
    ring)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => ?_⟩
  · simpa [Function.comp_def] using ((continuous_real_toNNReal.tendsto _).comp (h.const_sub T))
  change (T-halfScale T n).toNNReal < T.toNNReal
  have b := halfScaleRange ht n
  rw [Real.lt_toNNReal_iff_coe_lt,Real.coe_toNNReal _ (by linarith [b.2])]
  exact sub_lt_self _ b.1

theorem preterminalRead (ad : Adapted F X) (ht : 0 < T)
    (left : ∀ᵐ w ∂P, Tendsto (fun s => X s w) (𝓝[<] T.toNNReal) (𝓝 (X T.toNNReal w)))
    (reg : ∀ᵐ w ∂P, X T.toNNReal w ∈ Shift.regularMeasures) :
    ∃ Y, Measurable[⨆ n, dyadicInfo F ht n] Y ∧ Y =ᵐ[P] X T.toNNReal := by
  obtain ⟨out,mo,inv⟩ := recoverTrial
  let t (n) := (T-halfScale T n).toNNReal
  let c (w : Ω) (i : ℕ) := limsup (fun n => trial (X (t n) w) i) atTop
  let l : ℕ → MeasurableSpace Ω := fun n => dyadicInfo F ht n
  let L : MeasurableSpace Ω := ⨆ n, l n
  have mt (n) : Measurable[L] (X (t n)) :=
    (show Measurable[l n] (X (t n)) from ad _).mono (le_iSup _ n) le_rfl
  have mc : Measurable[L] c := by
    let : MeasurableSpace Ω := L
    apply Measurable.of_eval
    intro i
    apply Measurable.limsup (f:=fun n w => trial (X (t n) w) i)
    intro n
    exact (measurable_pi_apply i).comp (trialMeas.comp (mt n))
  refine ⟨out ∘ c,mo.comp mc,?_⟩
  filter_upwards [left,reg] with w hw hr
  have eq : c w = trial (X T.toNNReal w) := by
    ext i
    exact (((continuous_apply i).comp trialContinuous).continuousAt.tendsto.comp
      (hw.comp (dyadicApproach ht))).limsup_eq
  exact (congrArg out eq).trans (inv _ hr)

noncomputable def hitRead (x r : ℝ) := (detects x r).indicator (fun _ => (1:ℝ))

theorem hitReadMeas (x r : ℝ) : Measurable (hitRead x r) :=
  measurable_const.indicator (detectsMeas x r)

theorem hitReadEq {Y : Ω → FM} (cv : ∀ w, Continuous (v w))
    (eq : ∀ᵐ w ∂P, (Y w : Measure ℝ) = Paths.densityMeasure (v w)) (x r : ℝ) :
    (ballHit (fun w => frontier {y | (v w y : ℝ) = 0}) x r).indicator (fun _ => (1:ℝ)) =ᵐ[P]
      fun w => hitRead x r (Y w) := by
  classical
  filter_upwards [eq] with w hw
  exact if_congr (detectsSpec (cv w) hw x r).symm rfl rfl

theorem preterminalHitRead (ad : Adapted F X) (ht : 0 < T)
    (left : ∀ᵐ w ∂P, Tendsto (fun s => X s w) (𝓝[<] T.toNNReal) (𝓝 (X T.toNNReal w)))
    (cv : ∀ w, Continuous (v w))
    (eq : ∀ᵐ w ∂P, (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure (v w)) (x r : ℝ) :
    AEStronglyMeasurable[⨆ n, dyadicInfo F ht n]
      ((ballHit (fun w => frontier {y | (v w y : ℝ) = 0}) x r).indicator (fun _ => (1:ℝ))) P := by
  obtain ⟨Y,my,e⟩ := preterminalRead ad ht left (eq.mono fun w hw => ⟨v w,cv w,hw⟩)
  refine ⟨hitRead x r ∘ Y,((hitReadMeas x r).comp my).stronglyMeasurable,?_⟩
  exact (hitReadEq cv eq x r).trans (e.symm.mono fun w hw => congrArg (hitRead x r) hw)

variable [IsProbabilityMeasure P] {K : Kernel FM FM}

theorem physicalHit (ad : Adapted F X) (hs : 0 < s) (le : s ≤ T)
    (tr : Shift.Transition P F X s.toNNReal K) (cv : ∀ w, Continuous (v w))
    (eq : ∀ᵐ w ∂P, (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure (v w)) (x r : ℝ) :
    P[(ballHit (fun w => frontier {y | (v w y : ℝ) = 0}) x r).indicator
      (fun _ => (1:ℝ)) | F (T-s).toNNReal] =ᵐ[P]
      fun w => ∫ ν, hitRead x r ν ∂K (X (T-s).toNNReal w) := by
  have e : (T-s).toNNReal + s.toNNReal = T.toNNReal := by
    rw [← Real.toNNReal_add (sub_nonneg.mpr le) hs.le,sub_add_cancel]
  have ii : Integrable (fun w => hitRead x r (X T.toNNReal w)) P := by
    have mx : Measurable (X T.toNNReal) := ad.measurable
    exact (integrable_const (1:ℝ)).indicator (mx (detectsMeas x r))
  have cp := kernelProjection (s:=(T-s).toNNReal) ad tr (hitReadMeas x r) (by rw [e]; exact ii)
  rw [e] at cp
  exact (condExp_congr_ae (hitReadEq cv eq x r)).trans cp

end CriticalGeometry
