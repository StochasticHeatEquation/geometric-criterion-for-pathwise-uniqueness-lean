import OddHeat
import Actual.Construction

/- The pinned finite evolution has a bounded correction iteration inside
an outer iteration over strictly earlier emissions. An excessive gap
in the forcing survives subtraction of the two corrections. -/
open MeasureTheory Set Filter Unified SheTheorem Unified.Absorption
  Unified.Stable SHEClosed.Actual.Driven
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

variable {u v : Profile} {t d : ℝ} {M N : Tape} {μ ν : FiniteMeasure ℝ}

theorem dampGap {a b g : Profile} (ha : Strip a) (hb : Strip b) (hg : Excessive g)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ r, 0 < r → ∀ y, b r y - a r y ≤ C*g r y)
    (ht : 0 < t) (x : ℝ) : damp C b t x - damp C a t x ≤ g t x := by
  have hi : IntegrableOn (fun r => Real.exp (-C*(t-r)) * (C*g t x)) (Ioo 0 t) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  unfold damp
  rw [← integral_sub (hb.weighted hc t x) (ha.weighted hc t x)]
  refine (integral_mono_ae ((hb.weighted hc t x).sub (ha.weighted hc t x)) hi ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    simp only [Pi.sub_apply,← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hg.le t r hr x) hc)
    unfold smoothed
    rw [← integral_sub (hb.space t x r hr) (ha.space t x r hr),← integral_const_mul]
    refine integral_mono ((hb.space t x r hr).sub (ha.space t x r hr))
      ((hg.space t r hr x).const_mul _) fun y => ?_
    simp only [← mul_sub]
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (h r hr.1 y) (heatKernel_nonneg _ _)
  · have e := damp_affine_integral C (g t x) 0 ht
    simp only [zero_mul,add_zero] at e
    exact e.trans_le (sub_le_self _ (mul_nonneg (Real.exp_pos _).le (hg.pos _ ht x)))

theorem solveOrder (p : Scheme) (mu : Measurable (Function.uncurry u))
    (mv : Measurable (Function.uncurry v)) (gap : Excessive (fun r y => v r y - u r y))
    (ht : 0 < t) (x : ℝ) : solve p u t x ≤ solve p v t x := by
  have bound (n : ℕ) : ∀ t, 0 < t → ∀ x, q p v n t x - q p u n t x ≤ v t x - u t x := by
    induction n with
    | zero =>
      intro r hr y
      simpa only [q,sub_zero] using gap.pos r hr y
    | succ n ih =>
      intro r hr y
      refine dampGap (source_strip mu (q_good p mu n)) (source_strip mv (q_good p mv n))
        gap p.Cpos.le ?_ hr y
      intro a ha b
      have le : u a b - q p u n a b ≤ v a b - q p v n a b := by linarith [ih a ha b]
      have g := gain_le p (x:=b) le
      unfold src react
      linarith
  have e := le_of_tendsto ((q_lim p mv ht x).sub (q_lim p mu ht x))
    (Eventually.of_forall fun n => bound n t ht x)
  unfold solve
  linarith

theorem extraStart (hm : (μ : Measure ℝ) ≤ ν) (hd : 0 < d) :
    Excessive (fun t x => HeatStart.evolve ν (t+d) x - HeatStart.evolve μ (t+d) x) := by
  let E : FiniteMeasure ℝ := ⟨(ν : Measure ℝ) - (μ : Measure ℝ),inferInstance⟩
  have e (t x : ℝ) : HeatStart.evolve ν (t+d) x - HeatStart.evolve μ (t+d) x =
      HeatStart.evolve E (t+d) x := by
    by_cases h : 0 < t+d
    · rw [sub_eq_iff_eq_add]
      unfold HeatStart.evolve
      rw [← integral_add_measure (HeatStart.slice_integrable E h x) (HeatStart.slice_integrable μ h x),
        show (E : Measure ℝ)+(μ : Measure ℝ) = ν from Measure.sub_add_cancel_of_le hm]
    simp [HeatStart.evolve,heatKernel,h]
  simp_rw [e]
  exact Excessive.start E hd

noncomputable def shotWeight (p : Scheme) (M : Tape) (u : Profile) (z : Point) :=
  (M : Measure Point).real {z} * (Ioi (0 : ℝ≥0)).indicator (fun _ => strength p u z) z.1

theorem shotSum (p : Scheme) (u : Profile) {s : Finset Point}
    (hs : ∀ᵐ z ∂(M : Measure Point), z ∈ s) (t x : ℝ) :
    SHEClosed.Actual.Limit.shot (M : Measure Point) (strength p u) t x =
      ∑ z ∈ s, heatKernel (t-z.1) (x-z.2.1) * shotWeight p M u z := by
  have e : (M : Measure Point).restrict (s : Set Point) = M := Measure.restrict_eq_self_of_ae_mem hs
  unfold SHEClosed.Actual.Limit.shot
  rw [← e,setIntegral_finset s IntegrableOn.finset]
  apply Finset.sum_congr rfl
  intro z _
  rw [shotWeight,smul_eq_mul,mul_left_comm]

theorem weightOrder (p : Scheme) (em : (M : Measure Point) ≤ N)
    (ev : ∀ t, 0 < t → ∀ x, u t x ≤ v t x) (z : Point) :
    shotWeight p M u z ≤ shotWeight p N v z := by
  unfold shotWeight
  by_cases hz : z.1 ∈ Ioi (0 : ℝ≥0)
  · rw [indicator_of_mem hz,indicator_of_mem hz]
    have w := (cutoff_increment p.A z.2.1 p.radius p.shift p.power.1 p.power.2
      (ev z.1 (NNReal.coe_pos.mpr hz) z.2.1)).1
    exact mul_le_mul ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr (em _))
      (mul_le_mul_of_nonneg_right (sub_nonneg.mp w) (le_max_right _ _))
      (mul_nonneg ((SHEClosed.Joint.evolution p).bounds _ _).1 (le_max_right _ _))
      measureReal_nonneg
  simp [indicator_of_notMem hz]


theorem forcingGap (p : Scheme) (hm : (μ : Measure ℝ) ≤ ν) (hd : 0 < d)
    (em : (M : Measure Point) ≤ N) (hn : Sparse N)
    (ev : ∀ t, 0 < t → ∀ x, u t x ≤ v t x) :
    Excessive (fun t x => forcing p ν d N v t x - forcing p μ d M u t x) := by
  obtain ⟨s,hs⟩ := hn
  have he : ∀ᵐ z ∂(M : Measure Point), z ∈ s := ae_mono em hs
  let w := fun z => shotWeight p N v z - shotWeight p M u z
  have h (z) : 0 ≤ w z := sub_nonneg.mpr (weightOrder p em ev z)
  have e (t x : ℝ) : forcing p ν d N v t x - forcing p μ d M u t x =
      (HeatStart.evolve ν (t+d) x - HeatStart.evolve μ (t+d) x) +
      ∑ z ∈ s, heatKernel (t-z.1) (x-z.2.1) * w z := by
    rw [forcing,forcing,shotSum p v hs,shotSum p u he,add_sub_add_comm,← Finset.sum_sub_distrib]
    simp only [w,mul_sub]
  simp_rw [e]
  exact (extraStart hm hd).add (Excessive.finset s
    (fun z t x => heatKernel (t-z.1) (x-z.2.1) * w z)
    (fun z => Excessive.point _ _ _ (h z)))

theorem iterateOrder (p : Scheme) (hm : (μ : Measure ℝ) ≤ ν) (hd : 0 < d)
    (em : (M : Measure Point) ≤ N) (hn : Sparse N) (n : ℕ)
    (ht : 0 < t) (x : ℝ) : iterate p μ d n M t x ≤ iterate p ν d n N t x := by
  induction n generalizing t x with
  | zero => exact le_rfl
  | succ n ih =>
    have m (σ : FiniteMeasure ℝ) (W : Tape) :
        Measurable (Function.uncurry (forcing p σ d W (iterate p σ d n W))) :=
      (forcing_meas p σ d (iterate_meas p σ d n)).comp (f:=fun z => (W,z))
        (measurable_const.prodMk measurable_id)
    exact solveOrder p (m μ M) (m ν N) (forcingGap p hm hd em hn fun _ => ih) ht x

/-- Deleting any subset of a finite tape and reducing the initial
measure can only reduce the original finite evolution. The two tapes
may contain simultaneous marks and marks of unequal multiplicities. -/
theorem fieldOrder (p : Scheme) (hm : (μ : Measure ℝ) ≤ ν) (hd : 0 < d)
    (em : (M : Measure Point) ≤ N) (hn : Sparse N) (ht : 0 < t) (x : ℝ) :
    field p μ d M t x ≤ field p ν d N t x := by
  obtain ⟨s,hs⟩ := hn
  have he : ∀ᵐ z ∂(M : Measure Point), z ∈ s := ae_mono em hs
  obtain ⟨n,a,b⟩ := ((stabilize p μ d s (he.mono fun _ hz _ => hz) ht x).1.and
    (stabilize p ν d s (hs.mono fun _ hz _ => hz) ht x).1).exists
  rw [← a,← b]
  exact iterateOrder p hm hd em ⟨s,hs⟩ n ht x

end CriticalGeometry
