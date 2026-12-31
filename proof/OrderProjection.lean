import OrderGaussian
import Unified.LinearUnique16.Fields
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/- Stability for actual projected and unprojected mild fields on the
   same domain. Two localizations allow arbitrary a.s. finite input
   energies, without an expected mass or an expected energy hypothesis. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.Projection
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open Unified.LinearInputs16
open Unified.LinearInputs16.Unique (cut cut_le cut_eq cut_cover cut_stop cut_bound)
open OrderChain.Gaussian (inputEnergy vectorErr same_W_vector_limit)
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {T : ℝ≥0} {u v b : ScalarField Ω} {D : Set ℝ} {A : Heat}
  {L η : ℝ} {σ τ : Ω → ℝ≥0} {μ : Start Ω} {R : Source Ω}

lemma zero_field (P : Measure Ω) (F : Filtration ℝ≥0 m) (T : ℝ≥0) :
    FieldL2 P F T (0 : ScalarField Ω) :=
  ⟨measurable_const,ae_of_all _ fun _ => MemLp.zero⟩

lemma drive_onD (A : Heat) (T : ℝ≥0) (hb : Multiplier F D b L) (v : ScalarField Ω) :
    drive A T b (onD D v) = drive A T b v := by
  funext s ω y
  by_cases h : y ∈ D
  · simp [drive,onD,h]
  simp [drive,onD,h,hb.supp s ω y h]

lemma no_drift (A : Heat) (u : ScalarField Ω) (M : Ω → Space) (ω : Ω) (p : Plane) :
    value A 0 u M ω p = M ω p := by
  simp [value,Group16Stop.drift,slice]

lemma vector_zero (B : Integral P F T) (A : Heat) (hb : Multiplier F D b L) :
    ∀ᵐ ω ∂P, B.vector (drive A T b 0) T ω = 0 := by
  have hz := (zero_field P F T).drive_input A hb
  filter_upwards [B.sub _ _ hz hz] with ω he
  rw [← drive_sub,sub_zero,sub_self] at he
  exact he

lemma past_single (B : Integral P F T) (A : Heat) (hb : Multiplier F D b L)
    (hv : FieldL2 P F T v) (hs : IsStoppingTime F (liftTime σ)) (ht : ∀ᵐ ω ∂P, σ ω ≤ T) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, p.1.toNNReal ≤ σ ω →
      B.vector (drive A T b v) T ω p = B.vector (drive A T b (diffAt σ v 0)) T ω p := by
  have he := rational_strip ht (projected B A hb hv (zero_field P F T) hs)
  filter_upwards [he,vector_zero B A hb] with ω hw hz
  rw [hz] at hw
  filter_upwards [hw,ae_mono (time_le T) (Lp.coeFn_zero ℝ 2 (volume : Measure Plane))] with p h hp ht'
  specialize h ht'
  simpa only [hp,Pi.zero_apply,sub_zero] using h

def block (B C : Integral P F T) (A : Heat) (b v : ScalarField Ω) :=
  Past.field B A b v - Past.field C A b v

lemma block_pred (B C : Integral P F T) (ha : ScalarAdapted B) (hc : ScalarAdapted C)
    (A : Heat) (hb : Multiplier F D b L) (hv : FieldL2 P F T v) :
    PredictableField F (block B C A b v) :=
  sub_pred (Past.field_pred B A b v hb hv ha) (Past.field_pred C A b v hb hv hc)

lemma block_eq (B C : Integral P F T) (A : Heat) (hb : Multiplier F D b L)
    (hv : FieldL2 P F T v) :
    ∀ᵐ ω ∂P, slice (block B C A b v) ω =ᵐ[Clock.spaceTime T]
      fun p => B.vector (drive A T b v) T ω p - C.vector (drive A T b v) T ω p := by
  filter_upwards [Past.field_eq B A b v hb hv,Past.field_eq C A b v hb hv] with ω hw hw'
  exact hw.sub hw'

/-- A single estimated field, with arbitrary signs, can be tested against
    two integral operators. The output discount commutes with each. -/
lemma block_energy (B C : Integral P F T) (A : Heat) (hb : Multiplier F D b L)
    (hv : FieldL2 P F T v) (hη : 0 < η) :
    let G := weighted T hη (drive A T b v)
    energy P T η (block B C A b v) =
      ∫⁻ ω, ‖B.vector G T ω - C.vector G T ω‖ₑ ^ 2 ∂P := by
  intro G
  have hd (X Y : Space) : discount T hη (X-Y) = discount T hη X - discount T hη Y := by
    apply Lp.ext
    filter_upwards [disc_ae T hη (X-Y),disc_ae T hη X,disc_ae T hη Y,
      Lp.coeFn_sub (discount T hη X) (discount T hη Y),Lp.coeFn_sub X Y] with p hw hx hy hz he
    rw [hw,hz,he,Pi.sub_apply,Pi.sub_apply,hx,hy,mul_sub]
  have hi := hv.drive_input A hb
  apply lintegral_congr_ae
  filter_upwards [block_eq B C A hb hv,commute B hη hi,commute C hη hi] with ω hw h₁ h₂
  have hk : ⇑(B.vector (drive A T b v) T ω - C.vector (drive A T b v) T ω) =ᵐ[Clock.spaceTime T]
      fun p => B.vector (drive A T b v) T ω p - C.vector (drive A T b v) T ω p :=
    ae_mono (time_le T) (Lp.coeFn_sub _ _)
  have he := hw.trans hk.symm
  rw [cost_congr he,← disc_cost T hη,hd,h₁,h₂]

lemma half_level (a : ℝ≥0) (L : ℝ) : ∃ η, 0 < η ∧ noiseRate a L η ≤ 1/2 := by
  have h : Tendsto (fun η => noiseRate a L η) atTop (𝓝 0) := by
    simpa only [noiseRate,mul_zero] using
      (tendsto_const_nhds (x:=Real.sqrt coeff * Real.sqrt (a:ℝ) * L)).mul
        (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4))
  obtain ⟨η,hη,hq⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  exact ⟨η,hη,le_of_lt hq⟩

lemma absorb {x z : ℝ≥0∞} {q : ℝ} (hf : x ≠ ∞) (hq : q ≤ 1/2)
    (h : x ≤ ENNReal.ofReal q * x + z) : x ≤ 2*z := by
  by_cases he : z = ∞
  · simp [he]
  have ht := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf,he⟩) h
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) he,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal'] at ht
  rw [← ENNReal.toReal_le_toReal hf (ENNReal.mul_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ∞) he),
    ENNReal.toReal_mul,ENNReal.toReal_ofNat]
  have hl : max q 0 ≤ 1/2 := max_le hq (by norm_num)
  linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ x.toReal from ENNReal.toReal_nonneg)]

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

/-- Separate the feedback and the fixed-input projection error on two
    different stops. In particular τ may depend on the projected field. -/
lemma past_balance (B C : Integral P F T) (hD : MeasurableSet D)
    (hb : Multiplier F D b L) (hs : IsStoppingTime F (liftTime σ))
    (ht : ∀ᵐ ω ∂P, σ ω ≤ T) (hτ : IsStoppingTime F (liftTime τ)) (hτσ : ∀ ω, τ ω ≤ σ ω)
    (hu : Group16Stop.Mild P F T D A μ R 0 u (B.vector (drive A T b u) T))
    (hv : Group16Stop.Mild P F T D A μ R 0 v (C.vector (drive A T b v) T)) :
    let x := onD D (diffAt τ u v)
    let z := block B C A b (diffAt σ v 0)
    ∀ᵐ ω ∂P, ∀ᵐ p ∂strip T D, p.1.toNNReal ≤ τ ω →
      slice (diffAt τ u v) ω p = slice (Past.field B A b x + z) ω p := by
  intro x z
  have ht' := ht.mono fun ω hw => (hτσ ω).trans hw
  have hx := domain_maps hD (hu.1.stopped hv.1 hτ)
  have hy := hv.1.stopped (zero_field P F T) hs
  have hu' := rational_strip ht' (projected B A hb hu.1 hv.1 hτ)
  have hX := Past.field_eq B A b x hb hx
  unfold x at hX
  rw [drive_onD A T hb] at hX
  filter_upwards [hu.2,hv.2,hu',past_single B A hb hv.1 hs ht,past_single C A hb hv.1 hs ht,
    hX,block_eq B C A hb hy] with ω h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have hm := ae_mono (strip_le T D)
  filter_upwards [h₁,h₂,h₃.filter_mono hm,h₄.filter_mono hm,h₅.filter_mono hm,
    h₆.filter_mono hm,h₇.filter_mono hm] with p he hf hg hi hj hk hl hp
  have hp' := hp.trans (hτσ ω)
  have hd : slice (diffAt τ u v) ω p = slice u ω p - slice v ω p := by
    simp only [diffAt,slice,liftTime,WithTop.coe_le_coe,ite_eq_left hp,Pi.sub_apply]
  change _ = slice (Past.field B A b x) ω p + slice z ω p
  rw [hd,he,hf,no_drift,no_drift,hk,hl,← hg hp,← hi hp',← hj hp']
  ring

lemma stopped_bound (B C : Integral P F T) (ha : ScalarAdapted B) (hc : ScalarAdapted C)
    (hD : MeasurableSet D) (hb : Multiplier F D b L)
    (hs : IsStoppingTime F (liftTime σ)) (ht : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hτ : IsStoppingTime F (liftTime τ)) (hτσ : ∀ ω, τ ω ≤ σ ω)
    (hu : Group16Stop.Mild P F T D A μ R 0 u (B.vector (drive A T b u) T))
    (hv : Group16Stop.Mild P F T D A μ R 0 v (C.vector (drive A T b v) T))
    (hη : 0 < η) (hq : noiseRate B.a L η ≤ 1/2)
    (hf : energy P T η (diffAt τ u v) ≠ ∞) :
    energy P T η (onD D (diffAt τ u v)) ≤
      4 * energy P T η (block B C A b (diffAt σ v 0)) := by
  let x := onD D (diffAt τ u v)
  let y := Past.field B A b x
  let z := block B C A b (diffAt σ v 0)
  have hx := domain_maps hD (hu.1.stopped hv.1 hτ)
  have hy : PredictableField F y := Past.field_pred B A b x hb hx ha
  have hz : PredictableField F z :=
    block_pred B C ha hc A hb (hv.1.stopped (zero_field P F T) hs)
  have hxf : energy P T η x ≠ ∞ := ne_top_of_le_ne_top hf (domain_energy P T η D _)
  have he : energy P T η x ≤ energy P T η (y+z) := by
    refine le_trans ?_ (domain_energy P T η D (y+z))
    apply lintegral_mono_ae
    filter_upwards [past_balance B C hD hb hs ht hτ hτσ hu hv] with ω hw
    unfold x
    rw [domain_cost T hD,domain_cost T hD]
    apply lintegral_mono_ae
    filter_upwards [hw] with p hp
    by_cases h : p.1.toNNReal ≤ τ ω
    · rw [hp h]
    have he : ¬(p.1.toNNReal : WithTop ℝ≥0) ≤ liftTime τ ω :=
      fun hle => h (WithTop.coe_le_coe.mp hle)
    simp only [slice,diffAt,ite_eq_right he,mul_zero,eNorm_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0),zero_le]
  have hi : normη P T η x ≤ 2 * normη P T η z := by
    apply absorb (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hxf) hq
    exact (ENNReal.rpow_le_rpow he (by norm_num : (0:ℝ) ≤ 1/2)).trans
      ((norm_add (P:=P) hy hz T η).trans
        (add_le_add (noise_norm B A hb hx hη hxf) le_rfl))
  have hsq := pow_le_pow_left₀ zero_le hi 2
  rw [mul_pow,normη,normη,halfSq,halfSq] at hsq
  norm_num at hsq
  exact hsq

lemma cost_meas (T : ℝ≥0) (η : ℝ) {f : ScalarField Ω} (hp : PredictableField F f) :
    Measurable (fun ω => cost T η (slice f ω)) := by
  have : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  have hm : Measurable (scaled η f) :=
    ((wm _).comp measurable_snd).mul (Tail.Pred.meas (H:=f) hp)
  exact (hm.eNorm.pow_const (2:ℕ)).lintegral_prod_right'

/-- Remove the stop that depends on u, retaining only the stop on v. -/
lemma one_stop_bound (B C : Integral P F T) (ha : ScalarAdapted B) (hc : ScalarAdapted C)
    (hD : MeasurableSet D) (hb : Multiplier F D b L)
    (hs : IsStoppingTime F (liftTime σ)) (ht : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hu : Group16Stop.Mild P F T D A μ R 0 u (B.vector (drive A T b u) T))
    (hv : Group16Stop.Mild P F T D A μ R 0 v (C.vector (drive A T b v) T))
    (hη : 0 < η) (hq : noiseRate B.a L η ≤ 1/2) :
    energy P T η (onD D (diffAt σ u v)) ≤
      4 * energy P T η (block B C A b (diffAt σ v 0)) := by
  let τ := fun n => cut σ (u-v) n
  have hd := hu.1.sub hv.1
  have hs' (n) := cut_stop hs hd.pred n
  let X := fun n ω => cost T η (slice (onD D (diffAt (τ n) u v)) ω)
  have hmono : Monotone X := by
    intro i j hij ω
    have he : liftTime (τ i) ω ≤ liftTime (τ j) ω := by
      unfold τ
      rw [cut_eq,cut_eq]
      exact min_le_min le_rfl (energyStop_mono (u-v) hij ω)
    unfold X
    rw [domain_cost T hD,domain_cost T hD]
    apply lintegral_mono
    intro p
    by_cases h : (p.1.toNNReal : WithTop ℝ≥0) ≤ liftTime (τ i) ω
    · simp only [slice,diffAt,ite_eq_left h,ite_eq_left (h.trans he),le_refl]
    simp only [slice,diffAt,ite_eq_right h,mul_zero,eNorm_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0),zero_le]
  have hm n : Measurable (X n) :=
    cost_meas T η (domain_pred hD (hu.1.stopped hv.1 (hs' n)).pred)
  refine le_trans (b:=∫⁻ ω, ⨆ n, X n ω ∂P) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [cut_cover hd ht] with ω hw
    obtain ⟨n,hn⟩ := hw
    refine le_trans ?_ (le_iSup (fun i => X i ω) n)
    unfold X τ
    rw [domain_cost T hD,domain_cost T hD]
    apply lintegral_mono
    intro p
    simp only [slice,diffAt,liftTime,hn]
    exact le_rfl
  rw [lintegral_iSup hm hmono]
  apply iSup_le
  intro n
  have hf := cut_bound (P:=P) (T:=T) σ n (hu.1.stopped hv.1 (hs' n)).pred hη
  exact stopped_bound B C ha hc hD hb hs ht (hs' n) (cut_le _ _ _) hu hv hη hq hf

lemma weighted_finite (A : Heat) (hb : Multiplier F D b L) (hη : 0 < η)
    (hf : energy P T η v ≠ ∞) :
    inputEnergy P T (weighted T hη (drive A T b v)) ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (factor_fin η L) hf) ?_
  rw [energy,← lintegral_const_mul' _ _ (factor_fin η L)]
  exact lintegral_mono (drive_cost A hb hη T v)

variable {W : WhiteNoise P F}
    {Bₙ : ℕ → Integral P F T} {Qₙ : ℕ → Spatial →L[ℝ] Spatial}
    {U : ℕ → ScalarField Ω}

theorem localized_limit (h : ∀ k, ProjectedWhite (Bₙ k) W (Qₙ k))
    (hq : ∀ x, Tendsto (fun k => Qₙ k x) atTop (𝓝 x))
    (hD : MeasurableSet D) (hb : Multiplier F D b L)
    (hu : ∀ k, Group16Stop.Mild P F T D A μ R 0 (U k)
      ((Bₙ k).vector (drive A T b (U k)) T))
    (hv : Group16Stop.Mild P F T D A μ R 0 v (WalshLine.vector W T (drive A T b v) T))
    (hs : IsStoppingTime F (liftTime σ)) (ht : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hη : 0 < η) (hr : noiseRate 2 L η ≤ 1/2) (n : ℕ) :
    let τ := cut σ (v-0) n
    Tendsto (fun k => energy P T η (onD D (diffAt τ (U k) v))) atTop (𝓝 0) := by
  intro τ
  let C := WalshLine.integral W T
  have hc : ScalarAdapted C := (WalshLine.spec W T).adapt
  have hτ := cut_stop hs (hv.1.sub (zero_field P F T)).pred n
  have hv' := hv.1.stopped (zero_field P F T) hτ
  have hf := cut_bound (P:=P) (T:=T) σ n hv'.pred hη
  have hn := same_W_vector_limit h hq (weighted_mem hη (hv'.drive_input A hb))
    (weighted_finite A hb hη hf)
  have hn' := ENNReal.Tendsto.const_mul (a:=4) hn (Or.inr (by norm_num))
  rw [mul_zero] at hn'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hn'
    (fun _ => zero_le) ?_
  intro k
  have hr' : noiseRate (Bₙ k).a L η ≤ 1/2 := by rw [(h k).variance]; exact hr
  have he := one_stop_bound (Bₙ k) C (h k).adapt hc hD hb hτ
    (ht.mono fun ω hw => (cut_le σ (v-0) n ω).trans hw) (hu k) hv hη hr'
  rw [block_energy (Bₙ k) C A hb hv' hη] at he
  exact he

def layer (T : ℝ≥0) (v : ScalarField Ω) (n : ℕ) := cut (fun _ => T) (v-0) n

lemma layer_cover (hv : FieldL2 P F T v) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, layer T v n ω = T :=
  cut_cover (σ:=fun _ => T) (hv.sub (zero_field _ _ _)) (ae_of_all _ fun _ => le_rfl)

lemma original_mild (hb : Multiplier F D b L)
    (hv : Group16Stop.Mild P F T D A μ R 0 v (Group16Stop.white W A T b v)) :
    Group16Stop.Mild P F T D A μ R 0 v (WalshLine.vector W T (drive A T b v) T) := by
  have hi := hv.1.drive_input A hb
  have he : WalshLine.vector W T (drive A T b v) T =ᵐ[P] Group16Stop.white W A T b v :=
    (WalshLine.spec W T).identify hi (Tail.walshMap_spec Conv.basis W hi.pred hi.clock_two)
  refine ⟨hv.1,?_⟩
  filter_upwards [hv.2,he] with ω hw he'
  filter_upwards [hw] with p hp
  simpa only [value,he'] using hp

lemma scaled_limit (U : ℕ → ScalarField Ω) (hu : ∀ k, PredictableField F (U k))
    (hlo : Tendsto (fun k => energy P T η (U k)) atTop (𝓝 0)) :
    TendstoInMeasure (P.prod (Clock.spaceTime T)) (fun k => scaled η (U k)) atTop 0 := by
  have hl := Filter.Tendsto.ennrpow_const (1/2:ℝ) hlo
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] at hl
  refine tendstoInMeasure_of_tendsto_eLpNorm (p:=2) two_ne_zero ?_
  refine hl.congr' (Eventually.of_forall fun k => ?_)
  change normη P T η (U k) = eLpNorm (scaled η (U k) - 0) 2 (P.prod (Clock.spaceTime T))
  rw [sub_zero]
  exact norm_eq (P:=P) (hu k) T η

theorem layer_convergence (h : ∀ k, ProjectedWhite (Bₙ k) W (Qₙ k))
    (hq : ∀ x, Tendsto (fun k => Qₙ k x) atTop (𝓝 x))
    (hD : MeasurableSet D) (hb : Multiplier F D b L)
    (hu : ∀ k, Group16Stop.Mild P F T D A μ R 0 (U k)
      ((Bₙ k).vector (drive A T b (U k)) T))
    (hv : Group16Stop.Mild P F T D A μ R 0 v (Group16Stop.white W A T b v))
    (hη : 0 < η) (hr : noiseRate 2 L η ≤ 1/2) (n : ℕ) :
    TendstoInMeasure (P.prod (Clock.spaceTime T))
      (fun k => scaled η (onD D (diffAt (layer T v n) (U k) v))) atTop 0 := by
  have ht : IsStoppingTime F (liftTime (fun _ => T)) :=
    isStoppingTime_const F T
  apply scaled_limit (F:=F)
  · intro k
    exact domain_pred hD ((hu k).1.stopped hv.1
      (cut_stop ht (hv.1.sub (zero_field P F T)).pred n)).pred
  exact localized_limit h hq hD hb hu (original_mild hb hv) ht
    (ae_of_all _ fun _ => le_rfl) hη hr n

/-- Remove the weight pointwise on paths covered by a layer. -/
lemma recover_limit {k : ℕ → ℕ} {n : ℕ} {ω : Ω} {p : Plane}
    (hw : layer T v n ω = T) (ht : p.1.toNNReal ≤ T)
    (he : Tendsto (fun i => scaled η
      (onD D (diffAt (layer T v n) (U (k i)) v)) (ω,p)) atTop (𝓝 0)) :
    Tendsto (fun i => slice (onD D (U (k i))) ω p) atTop (𝓝 (slice (onD D v) ω p)) := by
  by_cases hp : p.2 ∈ D
  · have hl := (he.div_const (w (η/2) p)).add_const (slice v ω p)
    simpa only [scaled,slice,onD,indicator_of_mem hp,diffAt,liftTime,WithTop.coe_le_coe,
      hw,ite_eq_left ht,Pi.sub_apply,mul_div_cancel_left₀ _ (wp _ _).ne',zero_div,
      zero_add,sub_add_cancel] using hl
  simp only [slice,onD,indicator_of_notMem hp,tendsto_const_nhds]

/-- Passage to the original W for zero-extended fields on two domains.
    Each finite-rank theorem must apply to these actual mild fields.
    No convergence of either field and no moment bound are assumed.
    Comparison of terminal pairings is a separate problem. -/
theorem same_W_spacetime {D' : Set ℝ} {A' : Heat} {b' : ScalarField Ω} {L' : ℝ}
    {μ' : Start Ω} {R' : Source Ω} {U' : ℕ → ScalarField Ω} {v' : ScalarField Ω}
    (h : ∀ k, ProjectedWhite (Bₙ k) W (Qₙ k))
    (hq : ∀ x, Tendsto (fun k => Qₙ k x) atTop (𝓝 x))
    (hD : MeasurableSet D) (hD' : MeasurableSet D') (_hsub : D ⊆ D')
    (hb : Multiplier F D b L) (hb' : Multiplier F D' b' L')
    (_hsame : ∀ s ω y, y ∈ D → b s ω y = b' s ω y)
    (hu : ∀ k, Group16Stop.Mild P F T D A μ R 0 (U k)
      ((Bₙ k).vector (drive A T b (U k)) T))
    (hu' : ∀ k, Group16Stop.Mild P F T D' A' μ' R' 0 (U' k)
      ((Bₙ k).vector (drive A' T b' (U' k)) T))
    (hv : Group16Stop.Mild P F T D A μ R 0 v (Group16Stop.white W A T b v))
    (hv' : Group16Stop.Mild P F T D' A' μ' R' 0 v' (Group16Stop.white W A' T b' v'))
    (ho : ∀ k, ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T,
      0 ≤ slice (onD D (U k)) ω p ∧
      slice (onD D (U k)) ω p ≤ slice (onD D' (U' k)) ω p) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T,
      0 ≤ slice (onD D v) ω p ∧ slice (onD D v) ω p ≤ slice (onD D' v') ω p := by
  have : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  obtain ⟨η,hη,hr⟩ := half_level 2 L
  obtain ⟨ξ,hξ,hq'⟩ := half_level 2 L'
  have H n := layer_convergence h hq hD hb hu hv hη hr n
  have H' n := layer_convergence h hq hD' hb' hu' hv' hξ hq' n
  have pair (n m : ℕ) : ∀ᵐ ω ∂P, layer T v n ω = T → layer T v' m ω = T →
      ∀ᵐ p ∂Clock.spaceTime T,
        0 ≤ slice (onD D v) ω p ∧ slice (onD D v) ω p ≤ slice (onD D' v') ω p := by
    obtain ⟨k,hk,ha⟩ := (H n).exists_seq_tendsto_ae
    obtain ⟨l,hl,hb₁⟩ := ((H' m).comp hk.tendsto_atTop).exists_seq_tendsto_ae
    have ht : ∀ᵐ p ∂Clock.spaceTime T, p.1.toNNReal ≤ T := by
      rw [spaceTime_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
      exact Real.toNNReal_le_iff_le_coe.mpr hp.2
    filter_upwards [Measure.ae_ae_of_ae_prod ha, Measure.ae_ae_of_ae_prod hb₁,
      ae_all_iff.mpr ho] with ω hw₁ hw₂ hw₃ hn hm
    filter_upwards [hw₁,hw₂,ae_all_iff.mpr hw₃,ht] with p hx hy hz hp
    have hx' := (recover_limit (D:=D) (U:=U) (η:=η) (k:=k) hn hp hx).comp
      hl.tendsto_atTop
    have hy' := recover_limit (D:=D') (U:=U') (η:=ξ) (k:=k ∘ l) hm hp hy
    exact ⟨ge_of_tendsto hx' (Eventually.of_forall fun i => (hz (k (l i))).1),
      le_of_tendsto_of_tendsto hx' hy' (Eventually.of_forall fun i => (hz (k (l i))).2)⟩
  filter_upwards [layer_cover hv.1,layer_cover hv'.1,ae_all_iff.mpr
    (fun n => ae_all_iff.mpr (pair n))] with ω hl hr hh
  obtain ⟨n,hn⟩ := hl
  obtain ⟨m,hm⟩ := hr
  exact hh n m hn hm

end OrderChain.Projection

#check OrderChain.Projection.same_W_spacetime
#print axioms OrderChain.Projection.one_stop_bound
#print axioms OrderChain.Projection.localized_limit
#print axioms OrderChain.Projection.same_W_spacetime
