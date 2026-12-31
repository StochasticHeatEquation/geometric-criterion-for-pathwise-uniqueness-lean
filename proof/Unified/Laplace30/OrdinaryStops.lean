import Unified.Laplace30.Unweighted
import Unified.Laplace30.DebtPrimitive

/-! A sufficient unweighted Itô input for the coarse lower bound.
The actual drift is evaluated at ordinary time T+δ-s in the active
part of the stopped interval. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse

universe u
set_option maxHeartbeats 900000
local instance : BorelSpace State := Theory15.stateBorel

variable {α γ η δ e K R : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Paths.Process Ω} {a : Paths.Field Ω} {μ : State}

def stoppedValue (K e R δ : ℝ) (T : ℝ≥0) (X : Paths.Process Ω)
    (τ : Ω → ℝ≥0) (s : ℝ) (ω : Ω) :=
  let t := min ((T:ℝ)+δ-s).toNNReal (τ ω)
  payoff (V K e R ((T:ℝ)+δ-t)) (X t ω)

def stoppedRate (r : Regularization α) (γ K e R δ : ℝ) (T : ℝ≥0)
    (X : Paths.Process Ω) (a : Paths.Field Ω) (τ : Ω → ℝ≥0) (s : ℝ) (ω : Ω) :=
  let t := ((T:ℝ)+δ-s).toNNReal
  if t ≤ τ ω then
    stoppedValue K e R δ T X τ s ω *
      ∫ y, drift r.D r.ξ α γ K e R s (fun x => (a t ω x : ℝ)) y
  else 0

def OrdinaryStops (r : Regularization α) (γ K e R δ : ℝ) (T : ℝ≥0)
    (P : Measure Ω) (μ : State) (X : Paths.Process Ω) (a : Paths.Field Ω) : Prop :=
  ∃ τ : ℕ → Ω → ℝ≥0, (∀ᵐ ω ∂P, ∀ᶠ n in atTop, τ n ω = T) ∧
    (∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioc δ ((T:ℝ)+δ)), ∀ᵐ ω ∂P,
      Integrable (drift r.D r.ξ α γ K e R s (fun x =>
        (a ((T:ℝ)+δ-s).toNNReal ω x : ℝ)))) ∧
    ∀ n, OrdinaryDecomposition P δ ((T:ℝ)+δ) (payoff (V K e R ((T:ℝ)+δ)) μ)
      (stoppedValue K e R δ T X (τ n)) (stoppedRate r γ K e R δ T X a (τ n))

theorem raw_cost (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hK : 0 < K) (he : 0 < e) (hed : e*(α-α*γ) = 2)
    (hKe : 3*2^α*e ≤ (K * exp (-2*e))^(α-α*γ))
    (hR : 0 < R) (hD : Icc (-(R+Real.sqrt (24*e))) (R+Real.sqrt (24*e)) ⊆ r.D)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 3) {ω : Ω}
    (hi : Integrable (drift r.D r.ξ α γ K e R s (fun x =>
      (a ((T:ℝ)+δ-s).toNNReal ω x : ℝ)))) (τ : Ω → ℝ≥0) :
    -price K e R r.ξ γ s * stoppedValue K e R δ T X τ s ω ≤
      stoppedRate r γ K e R δ T X a τ s ω := by
  have hz : 0 ≤ stoppedValue K e R δ T X τ s ω := (exp_pos _).le
  unfold stoppedRate
  dsimp only
  split
  · have hb := space_debt r.positive ha.1 ha.2 hg.1 hg.2 hK rfl hed he hKe hs hs' hR hD
      (ae_of_all _ (fun y => (a ((T:ℝ)+δ-s).toNNReal ω y).coe_nonneg)) hi
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hb hz
  · have hξ := r.positive
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by unfold price span debt; positivity)) hz

theorem ordinary_to_terminal (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hK : 0 < K) (he : 0 < e) (hed : e*(α-α*γ) = 2)
    (hKe : 3*2^α*e ≤ (K * exp (-2*e))^(α-α*γ))
    (hR : 0 < R) (hD : Icc (-(R+Real.sqrt (24*e))) (R+Real.sqrt (24*e)) ⊆ r.D)
    (hξη : r.ξ ≤ η) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hη : δ^e = η) (ht : (T:ℝ) ≤ 2)
    (hl : OrdinaryStops r γ K e R δ T P μ X a) :
    exp (-(obs (V K e R ((T:ℝ)+δ)) μ + charge K e R r.ξ γ δ T T)) ≤
      ∫ ω, payoff (V K e R δ) (X T ω) ∂P := by
  obtain ⟨τ,hτ,hi,hdec⟩ := hl
  have hab : δ ≤ (T:ℝ)+δ := le_add_of_nonneg_left T.coe_nonneg
  have hmem : δ ∈ Icc δ ((T:ℝ)+δ) := ⟨le_rfl,hab⟩
  let z := fun n => stoppedValue K e R δ T X (τ n) δ
  have hb (n : ℕ) : ∀ᵐ ω ∂P, ‖z n ω‖ ≤ 1 := by
    filter_upwards with ω
    have ht' : (min ((T:ℝ)+δ-δ).toNNReal (τ n ω) : ℝ≥0) ≤ T := by
      simpa using (min_le_left T (τ n ω))
    have hp : 0 < (T:ℝ)+δ-(min ((T:ℝ)+δ-δ).toNNReal (τ n ω) : ℝ≥0) := by
      have h' := NNReal.coe_le_coe.mpr ht'
      linarith
    rw [Real.norm_of_nonneg (show 0 ≤ z n ω from (exp_pos _).le)]
    exact (profile_test (e := e) (R := R) hK hp).payoff_le _
  have hlim : Tendsto (fun n => ∫ ω, z n ω ∂P) atTop
      (𝓝 (∫ ω, payoff (V K e R δ) (X T ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => ((hdec n).state δ hmem).aestronglyMeasurable) (integrable_const _) hb ?_
    filter_upwards [hτ] with ω hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hw] with n hn
    simp [z,stoppedValue,hn]
  apply ge_of_tendsto' hlim
  intro n
  have bound := (hdec n).terminal hab
    (primitive_smooth (K := K) (e := e) (R := R) (ξ := r.ξ) (γ := γ) hδ)
    (q := price K e R r.ξ γ)
    (fun s hs => primitive_deriv (hδ.trans_le hs.1))
  have hn : payoff (V K e R ((T:ℝ)+δ)) μ ≤
      exp (primitive K e R r.ξ γ ((T:ℝ)+δ) - primitive K e R r.ξ γ δ) *
        ∫ ω, z n ω ∂P := by
    apply bound
    filter_upwards [hi,ae_restrict_mem measurableSet_Ioc] with s his hs
    filter_upwards [his] with ω hw
    exact raw_cost ha hg hK he hed hKe hR hD (hδ.trans hs.1) (by linarith [hs.2]) hw (τ n)
  rw [charge_eq hK he r.positive hξη hδ hη ht] at hn
  rw [neg_add,←sub_eq_add_neg,exp_sub,div_le_iff₀ (exp_pos _),mul_comm]
  exact hn

end Unified.Laplace30.Coarse
