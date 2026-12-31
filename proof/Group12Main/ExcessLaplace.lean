import Group12Main.ExcessTilt

/- Follow the local window formulas with the genuine density retained
   in PairedPaths.carrier and the excess price in Data.tilt. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open Unified.Resolve.Untilt Unified.Resolve.Occup Unified.Local18
open scoped NNReal ENNReal BoundedContinuousFunction
namespace SHEUnified.Group12.ExcessTilt
local notation "FM" => FiniteMeasure ℝ
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}
    {p : Parameters} {l : ℝ} {a j r : ℝ} {s t : ℝ≥0} {f : Probe} {ξ : Ω → FM} {B : Set Ω}


theorem ex_drift_integrable (h : Data p P F (fun _ => μ) X u)
    (a b R : ℝ) (n : ℕ) (hl : 0 < l) {s : ℝ≥0} (hs : (s:ℝ) ≤ stepTime n / 2) :
    Integrable (testDrift X u p.a p.j a b R n hl s) P :=
  ((ex_obs_integrable h.paths (price_int h (testWindow a b R n hl) (pole_cut n hs))).mono_measure
    (Measure.prod_mono (rate_sub n s) le_rfl)).integral_prod_right

theorem ex_drift_identity (h : Data p P F (fun _ => μ) X u)
    (a b R : ℝ) (n : ℕ) (hl : 0 < l) {s : ℝ≥0} (hs : (s:ℝ) ≤ stepTime n / 2) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (testDrift X u p.a p.j a b R n hl s ω) =
      ENNReal.ofReal (l^p.a) * windowDrift X u a b R p.a p.j n l s ω := by
  let f := testWindow a b R n hl
  have ha := drift_space (p := p) (f := f) (r := windowPole n) (u := u)
    (h.spatial f (pole_cut n hs))
  have hb := (ex_obs_integrable h.paths (price_int h f (pole_cut n hs))).prod_left_ae
  have mp : MeasurePreserving (fun v : ℝ => 1-stepTime n+v) (times s)
      (volume.restrict (Ioc (startAt n:ℝ) (stepIndex n s:ℝ))) := by
    rw [start_real,(index_early n hs).1]
    exact translation _ _
  have emb : MeasurableEmbedding (fun v : ℝ => 1-stepTime n+v) :=
    (Homeomorph.addLeft (1-stepTime n)).measurableEmbedding
  filter_upwards [ha,hb] with ω hi hj
  have hi' := mp.quasiMeasurePreserving.ae (ae_mono (rate_sub n s) hi)
  have pos : 0 ≤ᵐ[volume.restrict (Ioc (startAt n:ℝ) (stepIndex n s:ℝ))]
      fun v => obsRate X u p.a p.j f (windowPole n) v ω :=
    ae_of_all _ fun _ => obs_nonneg ..
  have iv : IntegrableOn (fun v => obsRate X u p.a p.j (testWindow a b R n hl) (windowPole n) v ω)
      (Ioc (startAt n:ℝ) (stepIndex n s:ℝ)) := hj.mono_measure (rate_sub n s)
  unfold testDrift
  rw [ofReal_integral_eq_lintegral_ofReal iv pos,
    ← mp.lintegral_comp_emb emb,windowDrift,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [hi',ae_restrict_mem measurableSet_Ioc] with v hv hvs
  exact rate_at_cut X u p a b R n hl (Ioc_subset_Ioc_right hs hvs) ω hv

theorem ex_cut_difference (h : Data p P F (fun _ => μ) X u)
    (a b R : ℝ) (n : ℕ) (hl : 0 < l) (hst : s ≤ t) (ht : (t:ℝ) ≤ stepTime n/2) :
    ∀ᵐ ω ∂P,
      (∫ v in Ioc (stepIndex n s:ℝ) (stepIndex n t:ℝ),
        obsRate X u p.a p.j (testWindow a b R n hl) (windowPole n) v ω) =
      testDrift X u p.a p.j a b R n hl t ω - testDrift X u p.a p.j a b R n hl s ω := by
  have i := (ex_obs_integrable h.paths (price_int h (testWindow a b R n hl)
    (pole_cut n ht))).prod_left_ae
  have h₀ := index_mono n (show 0 ≤ s from bot_le)
  rw [start_zero] at h₀
  have hs := NNReal.coe_le_coe.mpr h₀
  have hd : Ioc (startAt n:ℝ) (stepIndex n t:ℝ) \ Ioc (startAt n:ℝ) (stepIndex n s:ℝ) =
      Ioc (stepIndex n s:ℝ) (stepIndex n t:ℝ) := by
    ext v
    simp only [mem_Ioc,Set.mem_sdiff]
    grind
  filter_upwards [i] with ω hi
  rw [← hd]
  exact setIntegral_sdiff measurableSet_Ioc (hi.mono_measure (rate_sub n t))
    (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr (index_mono n hst)))

theorem ex_window_balance (h : Data p P F (fun _ => μ) X u)
    (a b R : ℝ) (n : ℕ) (hl : 0 < l) (hst : s ≤ t) (ht : (t:ℝ) ≤ stepTime n/2)
    {B : Set Ω} (hb : MeasurableSet[F (stepIndex n s)] B) :
    (∫ ω in B, windowExp X a b R n l t ω ∂P) = (∫ ω in B, windowExp X a b R n l s ω ∂P) +
      ((∫ ω in B, testDrift X u p.a p.j a b R n hl t ω ∂P) -
        ∫ ω in B, testDrift X u p.a p.j a b R n hl s ω ∂P) := by
  have hs := (NNReal.coe_le_coe.mpr hst).trans ht
  have e := ex_drift_balance h.tilt h.paths (price_int h (testWindow a b R n hl)
    (pole_cut n ht)) (index_mono n hst) (pole_cut n ht) hb
  have ee (v : ℝ≥0) (hv : (v:ℝ) ≤ stepTime n/2) :
      (∫ ω in B, ((testWindow a b R n hl).flow (windowPole n-stepIndex n v)).test
        (X (stepIndex n v) ω) ∂P) = ∫ ω in B, windowExp X a b R n l v ω ∂P :=
    integral_congr_ae (ae_of_all _ (test_window X a b R n hl hv))
  rw [ee t ht,ee s hs] at e
  refine e.trans (congrArg (_ + ·) ?_)
  rw [← integral_sub (ex_drift_integrable h a b R n hl ht).integrableOn
    (ex_drift_integrable h a b R n hl hs).integrableOn]
  exact integral_congr_ae (ae_restrict_of_ae (ex_cut_difference h a b R n hl hst ht))

theorem ex_drift_path (h : Data p P F (fun _ => μ) X u)
    (a b R : ℝ) (n : ℕ) (hl : 0 < l) :
    ∀ᵐ ω ∂P, Continuous (fun s => testDrift X u p.a p.j a b R n hl (min (halfCut n) s) ω) := by
  have hi := (ex_obs_integrable h.paths (price_int h (testWindow a b R n hl)
    (pole_cut n (half_real n).le))).prod_left_ae
  filter_upwards [hi] with ω hw
  exact drift_path_aux n (f := fun v => obsRate X u p.a p.j
    (testWindow a b R n hl) (windowPole n) v ω) hw

variable [F.IsComplete P]

omit [IsProbabilityMeasure P] in
theorem ex_obs_adapted {α : ℝ} (h : PairedPaths P F α (fun _ => μ) X u)
    (j : ℝ) (f : Probe) (r : ℝ) (w v : ℝ≥0) :
    Measurable[F v] (fun ω => ∫ s in Ioc (w:ℝ) (v:ℝ), obsRate X u α j f r s ω) := by
  classical
  let G := {ω | IsCadlag (fun t => X t ω)}
  have mg : MeasurableSet[F v] G := (Filtration.IsComplete.measurableSet_of_null
    (μ := P) (show P Gᶜ = 0 from mem_ae_iff.mp h.cadlag) v).of_compl
  let K (t : ℝ≥0) := G.indicator (fun ω => (f.flow (r-min v t)).test (X (min v t) ω))
  have hm (t) : Measurable[F v] (K t) :=
    (((f.flow _).measurable.comp (h.adapted _)).mono (F.mono (min_le_left ..)) le_rfl).indicator mg
  have hc (ω) : IsRightContinuous (fun t => K t ω) := by
    by_cases hw : ω ∈ G
    · simp only [K,indicator_of_mem hw]
      exact (Tail.cadlag_min (flow_cadlag f r hw) v).isRightContinuous
    simp only [K,indicator_of_notMem hw]
    exact continuous_const.isCadlag.isRightContinuous
  let J (z : Ω × ℝ) := K z.2.toNNReal z.1 * price u α j f r (min z.2.toNNReal v) z.1
  have mv : Measurable[F v] (fun ω => ∫ s in Ioc (w:ℝ) (v:ℝ), J (ω,s)) := by
    exact @rate_primitive_meas Ω (F v) K _ hm hc (price_min h.predictable α j f r v) w v
  intro S hS
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (mv hS)
  filter_upwards [h.cadlag] with ω hw
  have e : (∫ s in Ioc (w:ℝ) (v:ℝ), J (ω,s)) =
      ∫ s in Ioc (w:ℝ) (v:ℝ), obsRate X u α j f r s ω := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have le := Real.toNNReal_le_iff_le_coe.mpr hs.2
    simp only [J,K,indicator_of_mem (show ω ∈ G from hw),min_eq_right le,min_eq_left le,
      Real.coe_toNNReal s (w.coe_nonneg.trans hs.1.le),obsRate]
  simp only [mem_preimage,e]

omit [IsProbabilityMeasure P] in
theorem ex_drift_adapted {α : ℝ} (h : PairedPaths P F α (fun _ => μ) X u)
    (j a b R : ℝ) (n : ℕ) (hl : 0 < l) (s : ℝ≥0) :
    Measurable[F (stepIndex n s)] (testDrift X u α j a b R n hl s) :=
  ex_obs_adapted h j (testWindow a b R n hl) (windowPole n) (startAt n) _

theorem ex_noise_path (h : Data p P F (fun _ => μ) X u)
    (a b R : ℝ) (n : ℕ) (hl : 0 < l) :
    ∀ᵐ ω ∂P, IsCadlag (fun s => windowNoise X u p.a p.j a b R n hl s ω) := by
  filter_upwards [h.paths.cadlag,ex_drift_path h a b R n hl] with ω hy hd
  exact ((exp_path hy a b R n hl).sub hd.isCadlag).continuous_comp
    ((continuous_id.sub (continuous_const (y := windowExp X a b R n l 0 ω))).div_const (l^p.a))

theorem ex_noise_martingale (h : Data p P F (fun _ => μ) X u)
    (a b R : ℝ) (n : ℕ) (hl : 0 < l) {E : Set Ω}
    (me : MeasurableSet[F (stepIndex n 0)] E) :
    Martingale (windowNoise X u p.a p.j a b R n hl) (cutFiltration F n) (P.restrict E) := by
  let c := fun s => min (halfCut n) s
  have m0 (s) := F.mono (index_mono n (show 0 ≤ c s from bot_le))
  have sm (s) : StronglyMeasurable[F (stepIndex n (c s))]
      (windowNoise X u p.a p.j a b R n hl s) :=
    ((((window_exp_ad h.paths.adapted a b R n l (c s)).sub
      (ex_drift_adapted h.paths p.j a b R n hl (c s))).sub
      ((window_exp_ad h.paths.adapted a b R n l 0).mono (m0 s) le_rfl)).div_const _).stronglyMeasurable
  have ix := window_exp_int (P := P) h.paths.adapted a b R n hl
  have idr (s) := ex_drift_integrable h a b R n hl (half_le n s)
  have hi (s) : Integrable (windowNoise X u p.a p.j a b R n hl s) (P.restrict E) :=
    ((((ix (c s)).sub (idr s)).sub (ix 0)).div_const _).integrableOn
  refine ⟨sm,fun {s t} hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le (stepIndex n (c s))) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (sm s).aestronglyMeasurable).symm
  intro B hb _
  have bal := ex_window_balance h a b R n hl (min_le_min le_rfl hst) (half_le n t)
    (hb.inter (m0 s E me))
  rw [Measure.restrict_restrict (F.le _ _ hb)]
  unfold windowNoise
  rw [integral_div,integral_div,integral_sub ((ix (min (halfCut n) s)).sub' (idr s)).integrableOn (ix 0).integrableOn,
    integral_sub ((ix (min (halfCut n) t)).sub' (idr t)).integrableOn (ix 0).integrableOn,
    integral_sub (ix _).integrableOn (idr s).integrableOn,
    integral_sub (ix _).integrableOn (idr t).integrableOn,bal]
  ring

theorem ex_window_laplace (h : Data p P F (fun _ => μ) X u)
    (a b R : ℝ) (n : ℕ) (hl : 0 < l) {E : Set Ω}
    (me : MeasurableSet[F (stepIndex n 0)] E) :
    LaplaceTest (P.restrict E) (backwardWindow X a b R n)
      (windowDrift X u a b R p.a p.j n l) (halfCut n) l p.a := by
  refine ⟨cutFiltration F n,windowNoise X u p.a p.j a b R n hl,noise_initial ..,
    Locally.of_prop (ex_noise_martingale h a b R n hl me),
    ae_restrict_of_ae (ex_noise_path h a b R n hl),?_⟩
  intro t ht
  have ht' := (NNReal.coe_le_coe.mpr ht).trans_eq (half_real n)
  have hp := Real.rpow_pos_of_pos hl p.a
  filter_upwards [ae_restrict_of_ae (ex_drift_identity h a b R n hl ht')] with ω hw
  let d : ℝ≥0 := ⟨testDrift X u p.a p.j a b R n hl t ω / l^p.a,
    div_nonneg (test_drift_nonneg ..) hp.le⟩
  have ed : (d:ℝ) = testDrift X u p.a p.j a b R n hl t ω / l^p.a := rfl
  refine ⟨d,?_,?_⟩
  · rw [← ENNReal.ofReal_coe_nnreal]
    rw [ed]
    rw [ENNReal.ofReal_div_of_pos hp,hw,ENNReal.div_eq_inv_mul,← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,one_mul]
  change windowExp X a b R n l t ω = windowExp X a b R n l 0 ω +
    l^p.a * (windowNoise X u p.a p.j a b R n hl t ω + (d:ℝ))
  simp only [windowNoise,min_eq_right ht,ed]
  field_simp
  ring

end SHEUnified.Group12.ExcessTilt
end

#check @SHEUnified.Group12.ExcessTilt.ex_window_laplace
#print axioms SHEUnified.Group12.ExcessTilt.ex_window_laplace
