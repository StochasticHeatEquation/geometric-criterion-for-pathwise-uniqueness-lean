import Unified.Laplace30.CoarseBridge
import Unified.Laplace30.CoarseIntegral

/-! The stopped weighted Ito identity is an explicit remaining stochastic
input. The positivity of its integrated drift, the stopped expectation
bound, the passage to the terminal payoff and the constants are deduced. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse

universe u
local instance : BorelSpace State := Theory15.stateBorel

variable {α γ ξ η δ e K R : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Paths.Process Ω} {a : Paths.Field Ω} {μ : State}

def span (e R : ℝ) := 2*(R + Real.sqrt (24*e))
def charge (K e R ξ γ δ : ℝ) (T t : ℝ≥0) :=
  span e R * ∫ s in Ioc ((T:ℝ)+δ-t) ((T:ℝ)+δ), debt K e ξ γ s

def weighted (K e R ξ γ δ : ℝ) (T : ℝ≥0) (X : Paths.Process Ω) (t : ℝ≥0) (ω : Ω) :=
  exp (charge K e R ξ γ δ T t) * payoff (V K e R ((T:ℝ)+δ-t)) (X t ω)

def compensated (r : Regularization α) (γ K e R δ : ℝ) (T : ℝ≥0)
    (X : Paths.Process Ω) (a : Paths.Field Ω) (ω : Ω) (s : ℝ) :=
  let t := ((T:ℝ)+δ-s).toNNReal
  weighted K e R r.ξ γ δ T X t ω *
    (span e R * debt K e r.ξ γ s +
      ∫ y, drift r.D r.ξ α γ K e R s (fun x => (a t ω x : ℝ)) y)

/-- A local martingale contributes the zero mean M. Time s runs in
reverse, from T+delta-tau to T+delta. No expectation of the stopped
payoff is assumed. -/
def StoppedProfile (r : Regularization α) (γ K e R δ : ℝ) (T : ℝ≥0)
    (P : Measure Ω) (μ : State) (X : Paths.Process Ω) (a : Paths.Field Ω) : Prop :=
  ∃ (τ : ℕ → Ω → ℝ≥0) (M : ℕ → Ω → ℝ),
    (∀ᵐ ω ∂P, ∀ᶠ n in atTop, τ n ω = T) ∧
    (∀ᵐ ω ∂P, ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioc δ ((T:ℝ)+δ)),
      Integrable (drift r.D r.ξ α γ K e R s (fun x =>
        (a ((T:ℝ)+δ-s).toNNReal ω x : ℝ)))) ∧
    ∀ n, Integrable (M n) P ∧ (∫ ω, M n ω ∂P) = 0 ∧
      AEStronglyMeasurable (fun ω => weighted K e R r.ξ γ δ T X (τ n ω) ω) P ∧
      ∀ᵐ ω ∂P, τ n ω ≤ T ∧
        weighted K e R r.ξ γ δ T X (τ n ω) ω =
          payoff (V K e R ((T:ℝ)+δ)) μ + M n ω +
            ∫ s in Ioc ((T:ℝ)+δ-τ n ω) ((T:ℝ)+δ), compensated r γ K e R δ T X a ω s

theorem charge_bound (hK : 0 < K) (he : 0 < e) (hR : 0 < R)
    (hξ : 0 < ξ) (hξη : ξ ≤ η) (hδ : 0 < δ) (hη : δ^e = η)
    (ht : (T:ℝ) ≤ 2) {t : ℝ≥0} (ht' : t ≤ T) :
    charge K e R ξ γ δ T t ≤ charge K e R ξ γ δ T T ∧
    charge K e R ξ γ δ T T ≤ span e R * (2*e + (2:ℝ)^γ⁻¹*K) := by
  obtain ⟨hi,hb⟩ := time_debt hK he hξ hξη hδ hη T.coe_nonneg ht γ
  have hp : 0 ≤ span e R := by unfold span; positivity
  unfold charge
  rw [add_sub_cancel_left]
  refine ⟨mul_le_mul_of_nonneg_left (setIntegral_mono_set hi ?_ ?_) hp,
    mul_le_mul_of_nonneg_left hb hp⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h := hδ.trans hs.1
    change 0 ≤ debt K e ξ γ s
    unfold debt
    positivity
  · have h : (t:ℝ) ≤ T := by exact_mod_cast ht'
    exact ae_of_all _ (fun x hx => ⟨by linarith [hx.1],hx.2⟩)

theorem profile_test (hK : 0 < K) {s : ℝ} (hs : 0 < s) :
    Test (V K e R s) (K*s^(-e)) := by
  have hc : Continuous (V K e R s) := by unfold V square; fun_prop
  refine ⟨hc.measurable,fun _ => (V_pos hK hs).le,?_⟩
  intro x
  exact mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

theorem compensated_nonneg (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hK : 0 < K) (he : 0 < e) (hed : e*(α-α*γ) = 2)
    (hKe : 3*2^α*e ≤ (K * exp (-2*e))^(α-α*γ))
    (hR : 0 < R) (hD : Icc (-(R+Real.sqrt (24*e))) (R+Real.sqrt (24*e)) ⊆ r.D)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 3) {ω : Ω}
    (hi : Integrable (drift r.D r.ξ α γ K e R s (fun x =>
      (a ((T:ℝ)+δ-s).toNNReal ω x : ℝ)))) :
    0 ≤ compensated r γ K e R δ T X a ω s := by
  have hb := space_debt r.positive ha.1 ha.2 hg.1 hg.2 hK rfl hed he hKe hs hs' hR hD
    (ae_of_all _ (fun y => (a ((T:ℝ)+δ-s).toNNReal ω y).coe_nonneg)) hi
  unfold compensated weighted payoff
  refine mul_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le) ?_
  rw [add_comm]
  exact neg_le_iff_add_nonneg.mp hb

theorem stopped_to_terminal (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hK : 0 < K) (he : 0 < e) (hed : e*(α-α*γ) = 2)
    (hKe : 3*2^α*e ≤ (K * exp (-2*e))^(α-α*γ))
    (hR : 0 < R) (hD : Icc (-(R+Real.sqrt (24*e))) (R+Real.sqrt (24*e)) ⊆ r.D)
    (hξη : r.ξ ≤ η) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hη : δ^e = η) (ht : (T:ℝ) ≤ 2)
    (hl : StoppedProfile r γ K e R δ T P μ X a) :
    exp (-(obs (V K e R ((T:ℝ)+δ)) μ + charge K e R r.ξ γ δ T T)) ≤
      ∫ ω, payoff (V K e R δ) (X T ω) ∂P := by
  obtain ⟨τ,M,hτ,hint,hstop⟩ := hl
  let z := fun n ω => weighted K e R r.ξ γ δ T X (τ n ω) ω
  let b := charge K e R r.ξ γ δ T T
  have hb (n : ℕ) : ∀ᵐ ω ∂P, ‖z n ω‖ ≤ exp b := by
    filter_upwards [(hstop n).2.2.2] with ω hw
    have ht' := hw.1
    have ht'' : (τ n ω : ℝ) ≤ T := by exact_mod_cast ht'
    have hs : 0 < (T:ℝ)+δ-τ n ω := by linarith
    have hf := profile_test (e := e) (R := R) hK hs
    have he' := (charge_bound (γ := γ) hK he hR r.positive hξη hδ hη ht ht').1
    unfold z weighted payoff
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le)]
    exact (mul_le_of_le_one_right (exp_pos _).le (hf.payoff_le _)).trans (exp_le_exp.mpr he')
  refine remove_stops (stop := z) (fun n => (hstop n).2.2.1) hb ?_ ?_
  · filter_upwards [hτ] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω] with n hn
    simp [z,weighted,hn,b]
  · intro n
    obtain ⟨im,em,mz,hz⟩ := hstop n
    have iz : Integrable (z n) P := .of_bound mz (exp b) (hb n)
    let f := payoff (V K e R ((T:ℝ)+δ)) μ
    have ic := integrable_const (μ := P) f
    have hm : (∫ ω, f + M n ω ∂P) = f := by
      rw [integral_add ic im,em,integral_const,probReal_univ,one_smul,add_zero]
    refine hm.symm.le.trans (integral_mono_ae (ic.add im) iz ?_)
    filter_upwards [hz,hint] with ω hw hi
    change f + M n ω ≤ weighted K e R r.ξ γ δ T X (τ n ω) ω
    rw [hw.2]
    refine le_add_of_nonneg_right (integral_nonneg_of_ae ?_)
    have ht' : (τ n ω : ℝ) ≤ T := by exact_mod_cast hw.1
    have hsub : Ioc ((T:ℝ)+δ-τ n ω) ((T:ℝ)+δ) ⊆ Ioc δ ((T:ℝ)+δ) :=
      fun _ hx => ⟨by linarith [hx.1],hx.2⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hi,
      ae_restrict_mem measurableSet_Ioc] with s hs hx
    exact compensated_nonneg ha hg hK he hed hKe hR hD (hδ.trans (hsub hx).1)
      (by linarith [hx.2]) hs

def LocalizedIto (r : Regularization α) (γ : ℝ) (T : ℝ≥0) : Prop :=
  ∀ (Ω : Type u) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (F : Filtration ℝ≥0 m) [F.IsComplete Q] [F.IsRightContinuous]
    (D : ClockRoot.Driver Q F α) (μ : State) (X : Paths.Process Ω) (a : Paths.Field Ω),
    SchemePath D r.scheme γ μ X a → ∀ K e R δ : ℝ,
    0 < K → 0 < e → 0 < R → 0 < δ → δ ≤ 1 → StoppedProfile r γ K e R δ T Q μ X a

theorem actual_coarse_lower {H C₀ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (hC : 0 ≤ C₀) :
    let e := 2/(α-α*γ)
    ∃ C : ℝ, 0 < C ∧ ∀ (r : Regularization α) (T : ℝ≥0), 1 ≤ (T:ℝ) → (T:ℝ) ≤ 2 →
      ∀ P : Terminal, SchemeTerminal.{u} r γ T P → LocalizedIto.{u} r γ T →
      ∀ μ : State, (∫ y, heatKernel H y ∂μ.toMeasure) ≤ C₀ →
      ∀ R η : ℝ, 2 ≤ R → 0 < η → η ≤ 1 → r.ξ ≤ η →
      Icc (-(R+Real.sqrt (24*e))) (R+Real.sqrt (24*e)) ⊆ r.D →
      exp (-(C*(1+R+exp (R^2/H)))) ≤ value P (windowTest (Metric.ball 0 R) η) μ := by
  let d := α-α*γ
  let e := 2/d
  have hd : 0 < d := by unfold d; nlinarith [ha.1,hg.2]
  have he : 0 < e := by unfold e; positivity
  have hed : e*(α-α*γ) = 2 := div_mul_cancel₀ _ hd.ne'
  obtain ⟨K,hK,hKe⟩ := choose_weight hd he α
  have hk := zero_lt_one.trans_le hK
  let A := K * Real.sqrt (2*Real.pi*H)*C₀
  let B := 2*e + (2:ℝ)^γ⁻¹*K
  let ρ := Real.sqrt (24*e)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  refine ⟨A + 2*(1+ρ)*B,by positivity,?_⟩
  intro r T ht ht' P hs hi μ hμ R η hR hη hη' hξη hD
  obtain ⟨Ω,m,Q,ip,F,iF,jF,D,X,a,sol,eq⟩ := hs μ
  letI := m
  letI := ip
  letI := iF
  letI := jF
  let δ := η^e⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := Real.rpow_le_one hη.le hη' (by positivity)
  have hδη : δ^e = η := Real.rpow_inv_rpow hη.le he.ne'
  have hR' : 0 < R := by linarith
  have hstop := hi Ω Q F D μ X a sol K e R δ hk he hR' hδ hδ'
  have hend := stopped_to_terminal ha hg hk he hed hKe hR' hD hξη hδ hδ' hδη ht' hstop
  have hstart := weighted_start hk he hR' hH
    (show 1 ≤ (T:ℝ)+δ by linarith) (by linarith) μ hμ
  have hcharge := (charge_bound (γ := γ) hk he hR' r.positive hξη hδ hδη ht'
    (le_refl T)).2
  let W := 1+R+exp (R^2/H)
  have h1 : 1 ≤ W := by unfold W; linarith [exp_pos (R^2/H)]
  have hw : R + ρ ≤ (1+ρ)*W := by
    have h₂ : R ≤ W := by unfold W; linarith [exp_pos (R^2/H)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hρ]
  have hcost : obs (V K e R ((T:ℝ)+δ)) μ + charge K e R r.ξ γ δ T T ≤
      (A + 2*(1+ρ)*B)*W := by
    calc
      _ ≤ A * exp (R^2/H) + 2*(R+ρ)*B := add_le_add
        (hstart.trans_eq (by unfold A; ring)) hcharge
      _ ≤ A*W + 2*((1+ρ)*W)*B := add_le_add
        (mul_le_mul_of_nonneg_left (by unfold W; linarith) hA)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by norm_num)) hB.le)
      _ = _ := by ring
  have hm := ((scheme_data sol).adapted T).mono (F.le T) le_rfl
  have hf := window_test (J := Metric.ball 0 R) measurableSet_ball hη
  have hv := profile_test (e := e) (R := R) hk hδ
  refine (exp_le_exp.mpr (neg_le_neg hcost)).trans (hend.trans ?_)
  rw [value,eq,integral_map hm.aemeasurable (show Measurable (payoff (windowTest (Metric.ball 0 R) η)) from hf.obs_meas.neg.exp).aestronglyMeasurable]
  refine integral_mono ((hv.payoff_int _).comp_aemeasurable hm.aemeasurable)
    ((hf.payoff_int _).comp_aemeasurable hm.aemeasurable) ?_
  intro ω
  exact exp_le_exp.mpr (neg_le_neg
    (integral_mono (hf.int _) (hv.int _) (terminal_cover hδ hη hK hδη R)))


theorem actual_coarse_window {H C₀ B c C : ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) (hc : 0 < c) (hC : 0 < C)
    (mesh : Passage22.{u} ha hg) :
    let e := 2/(α-α*γ)
    ∃ b : ℝ, 0 < b ∧ ∀ (r : Regularization α) (T : ℝ≥0), 1 ≤ (T:ℝ) → (T:ℝ) ≤ 2 →
      ∀ P : Terminal, SchemeTerminal.{u} r γ T P → LocalizedIto.{u} r γ T →
      BridgeHalf.{u} r γ T c C → ∀ (μ π₀ : State),
      (∫ y, heatKernel H y ∂μ.toMeasure) ≤ C₀ → IsProbabilityMeasure π₀.toMeasure →
      Integrable (fun y : ℝ => y^2) π₀.toMeasure → (∫ y, y^2 ∂π₀.toMeasure) ≤ B →
      ∀ J : Set ℝ, MeasurableSet J → J ⊆ Icc (-2:ℝ) 2 →
      ∀ η z : ℝ, 0 < η → η ≤ 1 → η ≤ volume.real J → z ∈ Icc (0:ℝ) 1 → r.ξ ≤ η →
      Icc (-(3+Real.sqrt (24*e))) (3+Real.sqrt (24*e)) ⊆ r.D →
      b*z ≤ delta P (windowTest J η) μ (z.toNNReal • π₀) := by
  obtain ⟨D,_,lower⟩ := actual_coarse_lower.{u} ha hg hH hC₀
  have hL := exp_pos (-(D*(1+3+exp ((3:ℝ)^2/H))))
  obtain ⟨b,hb,h⟩ := actual_coarse_increment ha hg hB hc hC hL mesh
  refine ⟨b,hb,?_⟩
  intro r T ht ht' P hs hl hbr μ π₀ hμ hp hi hm J mj hj η z hη hη' hj' hz hξ hD
  exact h r T ht ht' P hs hbr μ π₀ hp hi hm J mj hj η z hη hj' hz
    (lower r T ht ht' P hs hl μ hμ 3 η (by norm_num) hη hη' hξ hD)

end Unified.Laplace30.Coarse
