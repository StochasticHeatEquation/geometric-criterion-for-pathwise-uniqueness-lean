import DotFutureBase
import DotRecordedCells

/-! On the given space, for each bounded time window a predictable
scalar integrand has finite recorded approximations in probability.
All coefficient averages are taken on earlier cells. Boundary rows
will be intersected with the actual window in the next file. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Tail SheTheorem
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace DotIntegrals.Future
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {r T : ℝ≥0} {C : Set Ω} {p : Ω → Ω}
open SHEClosed.Actual.Limit
open DotIntegrals.Recorded
variable {U : Ω → Plane → ℝ} {K N m' : ℕ}

def restrictPlane (r T : ℝ≥0) (f : Plane → ℝ) :=
  (Prod.fst ⁻¹' Ioc (r:ℝ) (T:ℝ)).indicator f

def stepOn (r T : ℝ≥0) (N K j : ℕ) (U : Ω → Plane → ℝ) (ω : Ω) :=
  restrictPlane r T (approx N K j U ω)

theorem approx_meas (h : PredictableField F (sample U)) (N K j : ℕ) :
    Measurable (fun p : Ω × Plane => approx N K j U p.1 p.2) := by
  classical
  let g := fun c (p : Ω × Plane) =>
    (Prod.snd ⁻¹' tile j c).indicator (fun z => coeff j c (trim K (U z.1))) p
  have he : (fun p : Ω × Plane => approx N K j U p.1 p.2) =
      fun p => ∑ c ∈ grid N K j, g c p := by
    funext p
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : p.2 ∈ tile j c <;> simp [g,hc]
  rw [he]
  apply Finset.measurable_sum
  intro c hc
  exact (((past_trim h K (fits hc).1 j).mono (F.le _) le_rfl).comp measurable_fst).indicator
    (measurable_snd (tile_meas ..))

theorem gap_meas {V : Ω → Plane → ℝ}
    (hu : Measurable (fun p : Ω × Plane => U p.1 p.2))
    (hv : Measurable (fun p : Ω × Plane => V p.1 p.2)) (T : ℝ≥0) :
    Measurable (fun ω => gap 2 T (U ω) (V ω)) := by
  have : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  have hg := (((hu.sub hv).eNorm.pow_const (2:ℝ)).lintegral_prod_right'
    (ν:=Clock.spaceTime T)).pow_const (1/(2:ℝ))
  have hu' (ω : Ω) : Measurable (U ω) := hu.comp (measurable_prodMk_left (x:=ω))
  have hv' (ω : Ω) : Measurable (V ω) := hv.comp (measurable_prodMk_left (x:=ω))
  have he (ω : Ω) := gap_eq (T:=T) (by norm_num : (0:ℝ) < 2) (hu' ω) (hv' ω)
  simp_rw [he]
  exact hg

theorem eventually_small [IsFiniteMeasure P] {f : ℕ → Ω → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n))
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 0))
    {d η : ℝ≥0∞} (hd : 0 < d) (hη : 0 < η) :
    ∀ᶠ n in atTop, P {ω | d ≤ f n ω} < η := by
  let A := fun n => {ω | d ≤ f n ω}
  have hm (n : ℕ) : MeasurableSet (A n) := measurableSet_le measurable_const (hf n)
  have hl := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop (μ:=P)
    (A:=(∅ : Set Ω)) MeasurableSet.empty hm (by
      filter_upwards [ht] with ω hw
      filter_upwards [hw.eventually (gt_mem_nhds hd)] with n hn
      exact iff_of_false (not_le.mpr hn) (notMem_empty _))
  rw [measure_empty] at hl
  exact hl.eventually (gt_mem_nhds hη)

theorem trim_ae (hu : Measurable (fun p : Ω × Plane => U p.1 p.2))
    (hl : LocallySquareIntegrable P (sample U)) (N : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun K => gap 2 N (trim K (U ω)) (U ω)) atTop (𝓝 0) := by
  filter_upwards [hl N] with ω hω
  have hm : Measurable (U ω) := hu.comp (measurable_prodMk_left (x:=ω))
  have he := path_gap (f:=U) (u:=fun _ _ => 0) ω N hm measurable_const
  have hz : sample (fun _ : Ω => fun _ : Plane => (0:ℝ)) = 0 := rfl
  rw [hz,sub_zero,gap_eq (by norm_num : (0:ℝ) < 2) hm measurable_const,← ENNReal.rpow_two,
    one_div,ENNReal.rpow_inv_rpow (by norm_num)] at he
  simp only [sub_zero] at he
  refine gap_dct (by norm_num : (0:ℝ)<2) (trim_meas hm) hm (fun z => ‖U ω z‖ₑ^(2:ℝ))
    (he ▸ hω) ?_ (ae_of_all _ (trim_pt (U ω)))
  exact fun K => ae_of_all _ fun z => ENNReal.rpow_le_rpow
    (by rw [← ofReal_norm,← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (trim_residual K _ _))
    (by norm_num)

theorem step_gap (hN : T ≤ N) (hs : ∀ ω, restrictPlane r T (U ω) = U ω)
    (ω : Ω) (K j : ℕ) :
    gap 2 T (U ω) (stepOn r T N K j U ω) ≤ gap 2 N (approx N K j U ω) (U ω) := by
  have hm : Clock.spaceTime T ≤ Clock.spaceTime N :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hN))
      le_rfl) le_rfl
  have he : U ω - stepOn r T N K j U ω =
      restrictPlane r T (U ω - approx N K j U ω) := by
    funext z
    by_cases h : z ∈ Prod.fst ⁻¹' Ioc (r:ℝ) (T:ℝ)
    · simp [stepOn,restrictPlane,h]
    · have hh := congrFun (hs ω) z
      rw [restrictPlane,indicator_of_notMem h] at hh
      simp [stepOn,restrictPlane,h,← hh]
  rw [gap_comm 2 N,gap,gap,he,restrictPlane,
    eLpNorm_indicator_eq_eLpNorm_restrict (measurable_fst measurableSet_Ioc).nullMeasurableSet]
  exact eLpNorm_mono_measure _ (Measure.restrict_le_self.trans hm)

theorem step_small [IsFiniteMeasure P] (hN : T ≤ N)
    (hu : Measurable (fun p : Ω × Plane => U p.1 p.2))
    (hp : PredictableField F (sample U)) (hl : LocallySquareIntegrable P (sample U))
    (hs : ∀ ω, restrictPlane r T (U ω) = U ω) {d : ℝ≥0∞} (hd : 0 < d) :
    ∀ᶠ K in atTop, ∀ᶠ j in atTop,
      P {ω | d ≤ gap 2 T (U ω) (stepOn r T N K j U ω)} ≤ d := by
  have hd' := ENNReal.half_pos hd.ne'
  have hm (K : ℕ) : Measurable (fun p : Ω × Plane => trim K (U p.1) p.2) :=
    cap_meas K measurable_snd.snd hu
  have ht := eventually_small (fun K => gap_meas (U:=fun ω => trim K (U ω)) (V:=U)
    (hm K) hu N) (trim_ae hu hl N) hd' hd'
  filter_upwards [ht] with K hK
  have hu' (ω) : Measurable (U ω) := hu.comp (measurable_prodMk_left (x:=ω))
  have ht' (ω) : Tendsto (fun j => gap 2 N (approx N K j U ω) (trim K (U ω))) atTop (𝓝 0) :=
    simple_gap (K:=K) (by norm_num : (0:ℝ) < 2) (trim_meas (hu' ω) K) (trim_bound K (U ω))
      (fun z hz => by simp [trim,cap,hz]) N
  have hj := eventually_small (P:=P) (fun j => gap_meas (U:=approx N K j U)
    (V:=fun ω => trim K (U ω)) (approx_meas hp N K j) (hm K) N)
    (ae_of_all _ ht') hd' hd'
  filter_upwards [hj] with j hJ
  refine (measure_mono ?_).trans ((measure_union_le ..).trans
    ((add_le_add hJ.le hK.le).trans_eq (ENNReal.add_halves d)))
  intro ω hω
  by_contra hh
  exact not_lt_of_ge hω ((step_gap hN hs ω K j).trans_lt
    ((gap_tri (by norm_num : (1:ℝ) ≤ 2) _ _ (trim K (U ω)) _).trans_lt
      ((ENNReal.add_lt_add (lt_of_not_ge fun h => hh (Or.inl h))
        (lt_of_not_ge fun h => hh (Or.inr h))).trans_eq (ENNReal.add_halves d))))

end DotIntegrals.Future
end
