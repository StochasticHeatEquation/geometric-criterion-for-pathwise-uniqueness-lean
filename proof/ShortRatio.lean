import InverseHeat

/- Work directly in physical units at every short ratio, including
the identity endpoint. The input need only be a finite measure. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Stable
  SHEClosed.Actual SHEClosed.Joint TopologicalSpace
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

local notation "FM" => FiniteMeasure ℝ
variable {s r h k γ C : ℝ} {μ : FM} {T : ℝ≥0} {n : ℕ}

theorem scale128 (ν : FM) {t : ℝ} (ht : t ∈ Icc (64:ℝ) 128) :
    heatMoment ν t ≤ 4*heatMoment ν 128 := by
  have p : 0 < t := by linarith [ht.1]
  have i : Integrable (heatKernel 128) (ν : Measure ℝ) := by
    simpa only [zero_sub,heatKernel_neg] using
      HeatStart.slice_integrable ν (show (0:ℝ)<128 by norm_num) 0
  rw [heatMoment,heatMoment,← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => heatKernel_nonneg _ _)
    (i.const_mul _) (ae_of_all _ fun y => ?_)
  have q : peak t ≤ 4*peak 128 := by
    unfold peak
    rw [← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,
      Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    nlinarith [Real.pi_pos,mul_le_mul_of_nonneg_left ht.1 Real.pi_pos.le]
  have e : -(y^2)/(2*t) ≤ -(y^2)/(2*128) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left ht.2 (sq_nonneg y)]
  change heatKernel t y ≤ 4*heatKernel 128 y
  rw [heatKernel,ite_eq_left p,heatKernel,ite_eq_left (show (0:ℝ)<128 by norm_num),← mul_assoc]
  exact mul_le_mul q (Real.exp_le_exp.mpr e) (Real.exp_pos _).le (by positivity)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω}

theorem deterministicRead (ini : ∀ᵐ w ∂P, X 0 w = μ) (mean : backwardHeat P F X)
    (T : ℝ≥0) (hr : 0 < r) (x : ℝ) :
    Integrable (fun w => HeatStart.evolve (X T w) r x) P ∧
    (∫ w, HeatStart.evolve (X T w) r x ∂P) = HeatStart.evolve μ (T+r) x := by
  rcases eq_or_ne T 0 with rfl|ht
  · have e : (fun w => HeatStart.evolve (X 0 w) r x) =ᵐ[P] fun _ => HeatStart.evolve μ r x :=
      ini.mono fun _ hw => by simp only [hw]
    exact ⟨(integrable_const _).congr e.symm, (integral_congr_ae e).trans (by simp)⟩
  obtain ⟨i,e⟩ := mean 0 T r x le_rfl (NNReal.coe_pos.mpr (pos_of_ne_zero ht)) hr
  rw [zero_add,Real.toNNReal_coe] at i e
  rw [Real.toNNReal_zero] at e
  refine ⟨i,?_⟩
  rw [← integral_condExp (F.le 0),integral_congr_ae e]
  have d : (fun w => HeatStart.evolve (X 0 w) (T+r) x) =ᵐ[P]
      fun _ => HeatStart.evolve μ (T+r) x := ini.mono fun _ hw => by simp only [hw]
  rw [integral_congr_ae d,integral_const,probReal_univ,one_smul]

theorem shortMean (ini : ∀ᵐ w ∂P, X 0 w = μ) (mean : backwardHeat P F X)
    (hk : 0 ≤ k) (hh : 0 < h) (hs : s ∈ Icc (h/2) h)
    (he : s + (T:ℝ) = h) (x : ℝ) :
    Integrable (fun w => heatMoment (focus s k x (X T w)) 128) P ∧
    (∫ w, heatMoment (focus s k x (X T w)) 128 ∂P) ≤
      (4*2^k) * heatMoment (focus h k x μ) 128 := by
  have ps : 0 < s := (half_pos hh).trans_le hs.1
  let t := (T:ℝ)+s*128
  have hp : t/h ∈ Icc (64:ℝ) 128 := by
    unfold t
    exact ⟨(le_div_iff₀ hh).mpr (by linarith [hs.1]),(div_le_iff₀ hh).mpr (by linarith [hs.2])⟩
  obtain ⟨i,e⟩ := deterministicRead ini mean T (show 0 < s*128 by positivity) x
  have aux (ν : FM) : heatMoment (focus s k x ν) 128 =
      s^(-k)*HeatStart.evolve ν (s*128) x := rawZoomMean ν k x ps (by norm_num)
  simp_rw [aux]
  refine ⟨i.const_mul _,?_⟩
  rw [integral_const_mul,e]
  have a := scale128 (focus h k x μ) hp
  rw [focus,rawZoomMean μ k x hh (by linarith [hp.1] : 0 < t/h),mul_div_cancel₀ _ hh.ne'] at a
  have b := Real.rpow_le_rpow_of_nonpos (half_pos hh) hs.1 (neg_nonpos.mpr hk)
  rw [Real.div_rpow hh.le (by norm_num : (0:ℝ) ≤ 2),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    div_inv_eq_mul] at b
  refine (mul_le_mul_of_nonneg_right b (HeatStart.nonneg _ _ _)).trans ?_
  calc
    _ = 2^k * (h^(-k)*HeatStart.evolve μ t x) := by unfold t; ring
    _ ≤ 2^k * (4*heatMoment (focus h k x μ) 128) :=
      mul_le_mul_of_nonneg_left a (by positivity)
    _ = _ := by ring

theorem shortInverse (ini : ∀ᵐ w ∂P, X 0 w = μ)
    (ad : Adapted F X) (mean : backwardHeat P F X) (tr : devTransition P F X k γ C)
    (hc : 0 ≤ C) (hg : 0 ≤ γ) (hk : 0 ≤ k) (hn : (32:ℝ) ≤ (n:ℝ)*(1-γ))
    (hh : 0 < h) (hs : s ∈ Icc (h/2) h) (he : s + (T:ℝ) = h) (x : ℝ)
    (ht : heatTrace P F μ X h k x T) :
    let Z := fun w => heatMoment (focus s k x (X T w)) 1
    Integrable (fun w => (1+Z w)^(-32:ℝ)) P ∧
    (∫ w, (1+Z w)^(-32:ℝ) ∂P) ≤ inversePrice C n * (1+heatMoment (focus h k x μ) 1)^(-32:ℝ) := by
  have ps := (half_pos hh).trans_le hs.1
  have pole : (T:ℝ) < h := by linarith
  have y (r : ℝ) (pr : 0 < r) (ν : FM) :
      heatMoment (focus r k x ν) 1 = heatRead r k r x ν := by
    rw [focus,rawZoomMean _ k x pr zero_lt_one,mul_one,heatRead]
  rw [y h hh]
  apply inverseMoment (heatReadPos hh k h x μ) hc hg hn
    ((heatReadMeas (sub_pos.mpr pole) h k x).comp (ad.measurable (i:=T)))
    ((heatMomentMeas zero_lt_one).comp ((focusMeas s k x).comp (ad.measurable (i:=T))))
    (fun w => heatMomentNonneg _ _)
  · intro w
    dsimp only [Function.comp_apply]
    rw [y s ps,show h-(T:ℝ) = s by linarith]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos ps hs.2 (neg_nonpos.mpr hk)) (HeatStart.nonneg _ _ _)
  · intro hz
    rcases eq_or_ne T 0 with rfl|pt
    · have null : P {w | heatRead h k (h-(↑(0:ℝ≥0):ℝ)) x (X 0 w) ≤ heatRead h k h x μ/2} = 0 := by
        apply measure_mono_null (t:={w | X 0 w ≠ μ}) _ (ae_iff.mp ini)
        intro w hw e
        simp only [mem_ofPred_eq,NNReal.coe_zero,sub_zero,e] at hw
        linarith
      simp only [Function.comp_apply]
      rw [measureReal_def,null,ENNReal.toReal_zero]
      positivity
    exact heatDescent ad mean tr hc hg (pos_of_ne_zero pt) pole ht hz n

end CriticalGeometry
