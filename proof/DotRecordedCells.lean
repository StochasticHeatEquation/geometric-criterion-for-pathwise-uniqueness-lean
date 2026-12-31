import DotRecordedGrid

/-! The local errors below compare an actual predictable representative to
a recorded finite sum. No coupling or independence from the auxiliary
coordinates is assumed. Both integrals are taken on the given space. -/
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace DotIntegrals.Recorded
open SHEClosed.Actual.Limit
open SheTheorem Gaussian Metric
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {a : ℝ} {N K m : ℕ} {c : Node} {idx : Record} {A : Ω → ArrayR}
    {u : E → Plane → ℝ} {U : Ω → Plane → ℝ} {X : Ω → E} {D : E → ArrayR}
    {Y : Ω → ℝ} {ε : ℝ} {d η : ℝ≥0∞}

theorem past_trim (hv : PredictableField F (sample U)) (K : ℕ) (hc : 2 ≤ c.1) (m : ℕ) :
    Measurable[F (start m c)] (fun ω => coeff m c (trim K (U ω))) := by
  let t := start m c
  let : MeasurableSpace Ω := F t
  let p : ℝ → Iic t := fun s => ⟨min s.toNNReal t,min_le_right s.toNNReal t⟩
  have hp : Measurable p := (measurable_real_toNNReal.min measurable_const).subtype_mk
  have hm : Measurable (fun z : Ω × Plane => sample U (p z.2.1).val z.1 z.2.2) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hu : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => sample U z.1.1 z.1.2 z.2) := hv
    exact hu.comp (((measurable_inclusion_predictable (𝓕:=F) (i:=t)).comp
      ((hp.comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd))
  have h := (cap_meas K (measurable_snd.comp measurable_snd) hm)
    |>.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (past m c))
  simp only [coeff,setAverage_eq,smul_eq_mul]
  apply measurable_const.mul
  convert h.measurable using 1
  ext ω
  apply setIntegral_congr_fun measurableSet_closedBall
  intro z hz
  have ht : z.1.toNNReal ≤ t :=
    Real.toNNReal_le_iff_le_coe.mpr (by rw [show (t:ℝ) = _ from start_eq hc];exact (earlier hc hz).1.2)
  simp [p,min_eq_left ht,trim,sample,Real.coe_toNNReal _ (earlier hc hz).1.1.le]

/-- Errors depend only on the field and array in the law. -/
def Risk (P : Measure Ω) (a : ℝ) (N : ℕ) (idx : Record) (X : Ω → E)
    (D : E → ArrayR) (u : E → Plane → ℝ) (Y : Ω → ℝ) (ε : ℝ) (η d : ℝ≥0∞) :=
  ∀ K m, P {ω | d ≤ gap a N (u (X ω)) (approx N K m u (X ω))} ≤ d →
    P {ω | ε < |Y ω - estimate idx N K m u D (X ω)|} ≤ η

theorem change_rep (hx : ∀ᵐ ω ∂P, u (X ω) =ᵐ[Clock.spaceTime N] U ω)
    (h : Risk P a N idx id (D ∘ X) U Y ε η d) : Risk P a N idx X D u Y ε η d := by
  intro K m he
  have agree : ∀ᵐ ω ∂P,
      estimate idx N K m u D (X ω) = estimate idx N K m U (D ∘ X) ω ∧
      approx N K m u (X ω) = approx N K m U ω ∧
      u (X ω) =ᵐ[Clock.spaceTime N] U ω := by
    filter_upwards [hx] with ω hw
    have htrim : trim K (u (X ω)) =ᵐ[Clock.spaceTime N] trim K (U ω) := by
      filter_upwards [hw] with z hz using congrArg (cap K z.2) hz
    have hc (c) (h : c ∈ grid N K m) :
        coeff m c (trim K (u (X ω))) = coeff m c (trim K (U ω)) := by
      have hm : volume.restrict (past m c) ≤ Clock.spaceTime N := by
        rw [on_strip]; exact Measure.restrict_mono (supports h) le_rfl
      rw [coeff,coeff,setAverage_eq,setAverage_eq,integral_congr_ae (ae_mono hm htrim)]
    refine ⟨Finset.sum_congr rfl fun c h => congrArg (· * D (X ω) (idx m c)) (hc c h),?_,hw⟩
    funext z
    unfold approx simple
    exact Finset.sum_congr rfl fun c h =>
      congrArg (fun y => (tile m c).indicator (fun _ => y) z) (hc c h)
  refine le_trans (measure_mono_ae ?_) (h K m (le_trans (measure_mono_ae ?_) he))
  · filter_upwards [agree] with ω hw
    simp only [hw.1,id_eq,imp_self]
  · filter_upwards [agree] with ω hw
    simp only [hw.2.1,id_eq]
    exact fun h' => h'.trans_eq (eLpNorm_congr_ae (hw.2.2.symm.sub EventuallyEq.rfl))

variable [IsProbabilityMeasure P] {W : WhiteNoise P F}

theorem white_cells (hA : WhiteRecord W idx A) (hp : PredictableField F (sample U))
    (N K m : ℕ) :
    Evaluates W N (sample (approx N K m U))
      (fun ω => estimate idx N K m U A ω) := by
  let p := fun ω => trim K (U ω)
  let η := fun c ω => coeff m c (p ω)
  let f := fun c => (cell m c).field (start m c) (stop m c) (η c)
  let Y := fun c ω => η c ω * A ω (idx m c)
  have he : sample (approx N K m U) = ∑ c ∈ grid N K m, f c := by
    funext s ω x
    simp only [sample,approx,simple,Finset.sum_apply]
    refine Finset.sum_congr rfl fun c hc => ?_
    exact congrFun (congrFun (congrFun (sample_eq (m:=m) (fits hc).1 (η c)) s) ω) x
  have hy : (fun ω => estimate idx N K m U A ω) = ∑ c ∈ grid N K m, Y c := by
    funext ω
    simp only [Finset.sum_apply,estimate,productSum,Y,η,p]
  rw [he,hy]
  apply evaluates_sum
  intro c hc
  have hb (ω) : ‖η c ω‖ ≤ (K:ℝ) :=
    past_bound (trim_bound K (U ω)) _ _
  have hm : Measurable[F (start m c)] (η c) := past_trim hp K (fits hc).1 _
  have hi : MemLp (η c) 2 P :=
    MemLp.of_bound (hm.mono (F.le _) le_rfl).aestronglyMeasurable _ (ae_of_all _ hb)
  obtain ⟨hp,hs,he'⟩ := eval_cell W (cell m c) (start_le m c) (stop_le hc) hm hi
  refine ⟨hp,hs,?_⟩
  filter_upwards [he',hA m c (fits hc).1] with ω hw he''
  change _ = η c ω * A ω (idx m c)
  rw [hw,blockIntegral,← he'']
  ring


variable [F.IsComplete P] [F.IsRightContinuous]

theorem white_error (hA : WhiteRecord W idx (D ∘ X))
    (hx : ∀ᵐ ω ∂P, u (X ω) =ᵐ[Clock.spaceTime N] U ω)
    (hf : ∀ ω, Measurable (U ω)) (hp : PredictableField F (sample U))
    (hl : LocallySquareIntegrable P (sample U))
    (hy : Y =ᵐ[P] fun ω => Real.sqrt 2 * localIntegral W hp hl N ω)
    (he : 0 < ε) (hd : d ≤ 1) (hb : whiteModulus ε d ≤ η) :
    Risk P 2 N idx X D u Y ε η d := by
  apply change_rep hx
  intro K m hk
  have hr := white_risk W hf (u:=approx N K m U) (fun _ => simple_meas ..)
    hp hl (white_cells hA hp N K m) hd hk he
  refine (measure_mono_ae ?_).trans (hr.trans hb)
  filter_upwards [hy] with ω hω
  simp only [hω,id_eq,imp_self]

open Stable
variable {ι : Stable.Index} {J : Stable.MarkedPRM ι P F} {I : ℝ≥0 → Ω → ℝ}

theorem jump_cells (hA : JumpArray J positive idx A) (hp : PredictableField F (sample U))
    (N K m : ℕ) :
    ∃ I, Compensated J (lift positive (approx N K m U)) I ∧
      I N =ᵐ[P] fun ω => estimate idx N K m U A ω := by
  let p := fun ω => trim K (U ω)
  let η := fun c ω => coeff m c (p ω)
  have he : lift positive (approx N K m U) =
      ∑ c ∈ grid N K m, atom positive m c (η c) := by
    funext z
    simp only [lift,approx,simple,Finset.sum_mul,Finset.sum_apply,atom,η,p]
  rw [he]
  refine comp_sum (Y:=fun c ω => η c ω * A ω (idx m c)) (T:=N) ?_
  intro c hc
  obtain ⟨J,hj,hj'⟩ := hA m c (fits hc).1
  have hb (ω) : ‖η c ω‖ ≤ (K:ℝ) :=
    past_bound (trim_bound K (U ω)) _ _
  refine ⟨_,pull_cell (fits hc).1 hb (past_trim hp K (fits hc).1 m) hj,?_⟩
  filter_upwards [hj' _ (stop_le hc)] with ω hw
  exact congrArg (η c ω * ·) hw


theorem jump_error (hA : StableRecord J idx (D ∘ X))
    (hx : ∀ᵐ ω ∂P, u (X ω) =ᵐ[Clock.spaceTime N] U ω)
    (hf : ∀ ω, Measurable (U ω)) (hp : PredictableField F (sample U))
    (hi : Compensated J (lift positive U) I) (hy : Y =ᵐ[P] I N)
    (he : 0 < ε) (hd : modulus ε (BridgeScale.C ι * d^ι.val + d) ≤ η) :
    Risk P ι.val N idx X D u Y ε η d := by
  apply change_rep hx
  intro K m hk
  obtain ⟨K',hj,hj'⟩ := jump_cells (stable_array hA) hp N K m
  have hr := jump_risk (w:=positive) (ι:=ι) (a:=ι.val)
    (measurable_id.max measurable_const) (BridgeScale.C_lt_top ι).ne
    (fun x => (BridgeScale.cost_scale ι x).le) hf (u:=approx N K m U)
    (fun _ => simple_meas ..) (zero_lt_one.trans ι.property.1) hk
  have hs := (hi.sub hj).isIntegral.risk_bound (hi.sub hj).predictable N he
  refine (measure_mono_ae ?_).trans (hs.trans (le_trans ?_ hd))
  · filter_upwards [hy,hj'] with ω hw hy'
    intro he'
    exact ⟨N,le_rfl,by simpa only [Pi.sub_apply,← hw,hy',id_eq] using he'⟩
  · exact add_le_add hr (add_le_add (ENNReal.div_le_div_right hr _)
      (ENNReal.div_le_div_right (mul_le_mul' le_rfl hr) _))

end DotIntegrals.Recorded
end
