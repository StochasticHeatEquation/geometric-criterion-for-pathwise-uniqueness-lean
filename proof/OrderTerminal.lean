import OrderProjection
import Unified.LinearUnique16.State

/- Deterministic reads for an arbitrary bounded Borel test, using
   the input-space projection of the very same white noise. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.Terminal
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open Unified.LinearInputs16 Unified.LinearInputs16.Unique
open OrderChain.Projection
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T t : ℝ≥0} {D : Set ℝ} {b u v : ScalarField Ω} {L M η : ℝ}
    {A : Heat} {K : Rows A} {σ : Ω → ℝ≥0} {μ : Start Ω} {R : Source Ω} {f : ℝ → ℝ}

def cutAtTest (σ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) := min (σ ω) t

lemma until_stop (hs : IsStoppingTime F (liftTime σ)) (t : ℝ≥0) :
    IsStoppingTime F (liftTime (cutAtTest σ t)) := by
  have he : liftTime (cutAtTest σ t) = fun ω => min (liftTime σ ω) (t : WithTop ℝ≥0) := by
    funext ω
    simp [liftTime,cutAtTest]
  rw [he]
  exact hs.min (isStoppingTime_const _ _)

def part (σ : Ω → ℝ≥0) (t : ℝ≥0) (D : Set ℝ) (K : Rows A) (f : ℝ → ℝ)
    (b u : ScalarField Ω) :=
  stopField (liftTime (cutAtTest σ t)) (testField D K f t b u)

lemma part_mem (hd : KernelDom K) (hD : MeasurableSet D) (hf : Measurable f)
    (hm : ∀ y, ‖f y‖ ≤ M) (hb : Multiplier F D b L) (hu : FieldL2 P F T u)
    (hs : IsStoppingTime F (liftTime σ)) (t : ℝ≥0) :
    FieldL2 P F T (part σ t D K f b u) :=
  stop_l2 (test_input hd hD hf hm t hb hu) (until_stop hs t)

def sq (P : Measure Ω) (T : ℝ≥0) (u : ScalarField Ω) :=
  ∫⁻ ω, ∫⁻ p, ‖slice u ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P

lemma sq_path (hu : FieldL2 P F T u) :
    (∫⁻ ω, pathEnergy u T ω ∂P) = sq P T u := by
  apply lintegral_congr
  intro ω
  have ha := slice_meas (show Tail.Pred F u from hu.pred) ω
  rw [Clock.spaceTime,lintegral_prod _ (ha.eNorm.pow_const (2:ℕ)).aemeasurable]
  simp only [pathEnergy,spatialEnergy,slice,eNorm_pow]

def bound (M L η : ℝ) (T : ℝ≥0) :=
  (ENNReal.ofReal (M*L))^2 * ENNReal.ofReal (Real.exp (η*T))
lemma bound_fin : bound M L η T ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

lemma part_bound (hd : KernelDom K) (hD : MeasurableSet D)
    (hm : ∀ y, ‖f y‖ ≤ M) (hb : Multiplier F D b L) (hη : 0 < η)
    (σ : Ω → ℝ≥0) (t : ℝ≥0) (u v : ScalarField Ω) :
    sq P T (part σ t D K f b u - part σ t D K f b v) ≤
      bound M L η T * energy P T η (onD D (diffAt σ u v)) := by
  rw [energy,← lintegral_const_mul' _ _ bound_fin]
  apply lintegral_mono
  intro ω
  dsimp only [bound]
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cost_lower T _ hη) zero_le)
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  apply lintegral_mono
  intro p
  by_cases he : 0 < p.1.toNNReal ∧ (p.1.toNNReal : WithTop ℝ≥0) ≤ liftTime (cutAtTest σ t) ω
  · have hσ : (p.1.toNNReal : WithTop ℝ≥0) ≤ liftTime σ ω :=
      he.2.trans (WithTop.coe_le_coe.mpr (min_le_left _ _))
    by_cases hp : p.2 ∈ D
    · simp only [slice,Pi.sub_apply,part,stopField,ite_eq_left he,testField,
        onD,indicator_of_mem hp,diffAt,ite_eq_left hσ,← mul_sub]
      rw [← mul_pow]
      apply pow_le_pow_left₀ zero_le
      rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul
        (mul_nonneg ((norm_nonneg _).trans (hm 0)) hb.nonneg)]
      apply ENNReal.ofReal_le_ofReal
      rw [norm_mul,norm_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (test_bound hd hD hm t _ _)
        (hb.bound _ _ _) (norm_nonneg _) ((norm_nonneg _).trans (hm 0))) (norm_nonneg _)
    simp [part,slice,stopField,he,testField,hb.supp _ _ _ hp]
  simp only [part,slice,Pi.sub_apply,stopField,ite_eq_right he,sub_self,eNorm_zero,
    zero_pow (by decide : (2:ℕ) ≠ 0),zero_le]

lemma part_zero (σ : Ω → ℝ≥0) (t : ℝ≥0) (D : Set ℝ) (K : Rows A)
    (f : ℝ → ℝ) (b : ScalarField Ω) : part σ t D K f b 0 = 0 := by
  funext s ω y
  simp only [part,stopField,testField,Pi.zero_apply,mul_zero,ite_self]

lemma part_at (B : Integral P F T) (hd : KernelDom K) (hD : MeasurableSet D)
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) (hb : Multiplier F D b L)
    (hu : FieldL2 P F T u) (hs : IsStoppingTime F (liftTime σ)) (ht : t ≤ T) :
    ∀ᵐ ω ∂P, σ ω = T →
      B.scalar (part σ t D K f b u) T ω = B.scalar (testField D K f t b u) t ω := by
  have h := B.stop _ (test_input hd hD hf hm t hb hu) (cutAtTest σ t) (until_stop hs t)
    (fun ω => (min_le_right _ _).trans ht)
  filter_upwards [h] with ω hw he
  have hω : cutAtTest σ t ω = t := by rw [cutAtTest,he,min_eq_right ht]
  rw [hω] at hw
  exact hw

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {Bₙ : ℕ → Integral P F T} {Qₙ : ℕ → Spatial →L[ℝ] Spatial}
    {U : ℕ → ScalarField Ω}

lemma from_second {X : ℕ → Ω → ℝ} (hm : ∀ k, Measurable (X k))
    (hs : Tendsto (fun k => ∫⁻ ω, ‖X k ω‖ₑ ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (X k) 2 P) atTop (𝓝 0) := by
  have h := Filter.Tendsto.ennrpow_const (1/2:ℝ) hs
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  change _ = eLpNorm (X k) 2 P
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (hm k).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat]

/-- Joint stability for a varying input and a varying projection. -/
theorem moving (h : ∀ k, ProjectedWhite (Bₙ k) W (Qₙ k))
    (hq : ∀ x, Tendsto (fun k => Qₙ k x) atTop (𝓝 x))
    (hu : ∀ k, FieldL2 P F T (U k)) (hv : FieldL2 P F T v)
    (hf : sq P T v ≠ ∞)
    (he : Tendsto (fun k => sq P T (U k - v)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun k => (Bₙ k).scalar (U k) T) atTop (WalshLine.scalar W T v T) := by
  let X := fun k => (Bₙ k).scalar (U k - v) T
  let Y := fun k => (Bₙ k).scalar v T - WalshLine.scalar W T v T
  have hm₁ (k) : Measurable (X k) :=
    ((h k).adapt _ ((hu k).sub hv) T le_rfl).mono (F.le T) le_rfl
  have hm₂ (k) : Measurable (Y k) :=
    (((h k).adapt _ hv T le_rfl).mono (F.le T) le_rfl).sub
      (((WalshLine.spec W T).adapt _ hv T le_rfl).mono (F.le T) le_rfl)
  have h₂ := ENNReal.Tendsto.const_mul (a:=2) he (Or.inr (by norm_num))
  rw [mul_zero] at h₂
  have hx : Tendsto (fun k => eLpNorm (X k) 2 P) atTop (𝓝 0) := by
    apply from_second hm₁
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
      (fun _ => zero_le) ?_
    intro k
    by_cases hh : sq P T (U k-v) = ∞
    · simp [hh]
    have hb := (Bₙ k).scalar_variance _ ((hu k).sub hv) hh
    rw [(h k).variance] at hb
    simpa [X,sq] using hb
  have hy := from_second hm₂ (OrderChain.Gaussian.scalar_limit h hq hv
      (by rw [sq_path hv]; exact hf)).2
  have hz := hx.add hy
  rw [zero_add] at hz
  apply tendstoInMeasure_of_tendsto_eLpNorm (p:=2) two_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun _ => zero_le) ?_
  intro k
  refine (eLpNorm_congr_ae ?_).le.trans (eLpNorm_add_le (f:=X k) (g:=Y k) (by norm_num))
  filter_upwards [scalar_sub (Bₙ k) (hu k) hv] with ω hw
  simp only [X,Y,Pi.add_apply,Pi.sub_apply,hw]
  ring

lemma white_mild
    (hb : Multiplier F D b L)
    (hv : Group16Stop.Mild P F T D A μ R 0 v (Group16Stop.white W A T b v)) :
    Group16Stop.Mild P F T D A μ R 0 v (WalshLine.vector W T (drive A T b v) T) := by
  have hi := hv.1.drive_input A hb
  have he : WalshLine.vector W T (drive A T b v) T =ᵐ[P] Group16Stop.white W A T b v :=
    (WalshLine.spec W T).identify hi (Tail.walshMap_spec Conv.basis W hi.pred hi.clock_two)
  refine ⟨hv.1,?_⟩
  filter_upwards [hv.2,he] with ω hw he'
  filter_upwards [hw] with p hp
  simpa only [Group16Stop.value,he'] using hp

lemma layer_stop (hv : FieldL2 P F T v) (n : ℕ) :
    IsStoppingTime F (liftTime (layer T v n)) :=
  cut_stop (σ:=fun _ => T) (isStoppingTime_const F T)
    (hv.sub (zero_field P F T)).pred n

theorem stopped_read (h : ∀ k, ProjectedWhite (Bₙ k) W (Qₙ k))
    (hq : ∀ x, Tendsto (fun k => Qₙ k x) atTop (𝓝 x))
    (hd : KernelDom K) (hD : MeasurableSet D) (hb : Multiplier F D b L)
    (hu : ∀ k, Group16Stop.Mild P F T D A μ R 0 (U k)
      ((Bₙ k).vector (drive A T b (U k)) T))
    (hv : Group16Stop.Mild P F T D A μ R 0 v (Group16Stop.white W A T b v))
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) (t : ℝ≥0) (n : ℕ) :
    let G := part (layer T v n) t D K f b
    TendstoInMeasure P (fun k => (Bₙ k).scalar (G (U k)) T) atTop
      (WalshLine.scalar W T (G v) T) := by
  intro G
  obtain ⟨η,hη,hr⟩ := half_level 2 L
  have hs := layer_stop hv.1 n
  have hf₁ := (hv.1.stopped (zero_field P F T) hs).pred
  have hfin := cut_bound (P:=P) (T:=T) (fun _ => T) n hf₁ hη
  have hb₀ := part_bound (P:=P) (T:=T) hd hD hm hb hη (layer T v n) t v 0
  rw [part_zero,sub_zero] at hb₀
  have hl : Tendsto (fun k => energy P T η (onD D (diffAt (layer T v n) (U k) v)))
      atTop (𝓝 0) :=
    localized_limit h hq hD hb hu (white_mild hb hv) (σ:=fun _ => T)
      (isStoppingTime_const F T) (ae_of_all _ fun _ => le_rfl) hη hr n
  apply moving h hq (fun k => part_mem hd hD hf hm hb (hu k).1 hs t)
    (part_mem hd hD hf hm hb hv.1 hs t)
  · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top bound_fin
      (ne_top_of_le_ne_top hfin (domain_energy P T η D _))) hb₀
  have hlim := ENNReal.Tendsto.const_mul (a:=bound M L η T) hl (Or.inr bound_fin)
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) (fun k => part_bound hd hD hm hb hη _ _ (U k) v)

lemma drop_drift (B : Integral P F T) (D : Set ℝ) (K : Rows A)
    (μ : Start Ω) (R : Source Ω) (b u : ScalarField Ω) (f : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :
    state B D K μ R b 0 u f t ω =
      ((∫ y in D, propTest D K f t 0 y ∂(μ ω).toMeasure) +
       (∫ q in Iic t ×ˢ D, propTest D K f t q.1 q.2 ∂(R ω).toMeasure)) +
      B.scalar (testField D K f t b u) t ω := by
  have hz : testField D K f t 0 u = 0 := by
    funext s ω y
    simp [testField]
  rw [state,hz]
  simp [slice]

theorem subsequence (h : ∀ k, ProjectedWhite (Bₙ k) W (Qₙ k))
    (hq : ∀ x, Tendsto (fun k => Qₙ k x) atTop (𝓝 x))
    (hd : KernelDom K) (hD : MeasurableSet D) (hb : Multiplier F D b L)
    (hu : ∀ k, Group16Stop.Mild P F T D A μ R 0 (U k)
      ((Bₙ k).vector (drive A T b (U k)) T))
    (hv : Group16Stop.Mild P F T D A μ R 0 v (Group16Stop.white W A T b v))
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) (ht : t ≤ T) (n : ℕ)
    {k : ℕ → ℕ} (hk : StrictMono k) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ᵐ ω ∂P, layer T v n ω = T →
      Tendsto (fun i => state (Bₙ (k (l i))) D K μ R b 0 (U (k (l i))) f t ω)
        atTop (𝓝 (state (WalshLine.integral W T) D K μ R b 0 v f t ω)) := by
  have hlim := stopped_read h hq hd hD hb hu hv hf hm t n
  obtain ⟨l,hl,hp⟩ := (hlim.comp hk.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨l,hl,?_⟩
  have hs := layer_stop hv.1 n
  have h₁ i := part_at (Bₙ i) hd hD hf hm hb (hu i).1 hs ht
  have h₂ := part_at (WalshLine.integral W T) hd hD hf hm hb hv.1 hs ht
  filter_upwards [hp,ae_all_iff.mpr h₁,h₂] with ω hw he he' hω
  have hw' : Tendsto
      (fun i => (Bₙ (k (l i))).scalar (testField D K f t b (U (k (l i)))) t ω)
      atTop (𝓝 ((WalshLine.integral W T).scalar (testField D K f t b v) t ω)) := by
    rw [← he' hω]
    exact hw.congr' (Eventually.of_forall fun i => he _ hω)
  simp_rw [drop_drift]
  exact tendsto_const_nhds.add hw'

/-- No state convergence premise and no moment premise. The finite-rank
    order must at this stage apply to the indicated bounded test f. -/
theorem same_W_terminal {D' : Set ℝ} {A' : Heat} {K' : Rows A'}
    {b' : ScalarField Ω} {L' : ℝ} {μ' : Start Ω} {R' : Source Ω}
    {U' : ℕ → ScalarField Ω} {v' : ScalarField Ω}
    (h : ∀ k, ProjectedWhite (Bₙ k) W (Qₙ k))
    (hq : ∀ x, Tendsto (fun k => Qₙ k x) atTop (𝓝 x))
    (hd : KernelDom K) (hd' : KernelDom K')
    (hD : MeasurableSet D) (hD' : MeasurableSet D') (_hsub : D ⊆ D')
    (hb : Multiplier F D b L) (hb' : Multiplier F D' b' L')
    (_hsame : ∀ s ω y, y ∈ D → b s ω y = b' s ω y)
    (hu : ∀ k, Group16Stop.Mild P F T D A μ R 0 (U k)
      ((Bₙ k).vector (drive A T b (U k)) T))
    (hu' : ∀ k, Group16Stop.Mild P F T D' A' μ' R' 0 (U' k)
      ((Bₙ k).vector (drive A' T b' (U' k)) T))
    (hv : Group16Stop.Mild P F T D A μ R 0 v (Group16Stop.white W A T b v))
    (hv' : Group16Stop.Mild P F T D' A' μ' R' 0 v' (Group16Stop.white W A' T b' v'))
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) (_hpos : ∀ y, 0 ≤ f y) (ht : t ≤ T)
    (ho : ∀ k, ∀ᵐ ω ∂P, 0 ≤ state (Bₙ k) D K μ R b 0 (U k) f t ω ∧
      state (Bₙ k) D K μ R b 0 (U k) f t ω ≤ state (Bₙ k) D' K' μ' R' b' 0 (U' k) f t ω) :
    ∀ᵐ ω ∂P, 0 ≤ state (WalshLine.integral W T) D K μ R b 0 v f t ω ∧
      state (WalshLine.integral W T) D K μ R b 0 v f t ω ≤
        state (WalshLine.integral W T) D' K' μ' R' b' 0 v' f t ω := by
  have pair (n m : ℕ) : ∀ᵐ ω ∂P, layer T v n ω = T → layer T v' m ω = T →
      0 ≤ state (WalshLine.integral W T) D K μ R b 0 v f t ω ∧
      state (WalshLine.integral W T) D K μ R b 0 v f t ω ≤
        state (WalshLine.integral W T) D' K' μ' R' b' 0 v' f t ω := by
    obtain ⟨k,hk,hx⟩ := subsequence h hq hd hD hb hu hv hf hm ht n (k:=id) strictMono_id
    obtain ⟨l,hl,hy⟩ := subsequence h hq hd' hD' hb' hu' hv' hf hm ht m hk
    filter_upwards [hx,hy,ae_all_iff.mpr ho] with ω ha hb₁ hc hn hm'
    have hx' := (ha hn).comp hl.tendsto_atTop
    exact ⟨ge_of_tendsto hx' (Eventually.of_forall fun i => (hc (k (l i))).1),
      le_of_tendsto_of_tendsto hx' (hb₁ hm') (Eventually.of_forall fun i => (hc (k (l i))).2)⟩
  filter_upwards [layer_cover hv.1,layer_cover hv'.1,ae_all_iff.mpr
    (fun n => ae_all_iff.mpr (pair n))] with ω hl hr hh
  obtain ⟨n,hn⟩ := hl
  obtain ⟨m,hm⟩ := hr
  exact hh n m hn hm

end OrderChain.Terminal

#check OrderChain.Terminal.stopped_read
#check OrderChain.Terminal.same_W_terminal
#print axioms OrderChain.Terminal.moving
#print axioms OrderChain.Terminal.subsequence
#print axioms OrderChain.Terminal.same_W_terminal
