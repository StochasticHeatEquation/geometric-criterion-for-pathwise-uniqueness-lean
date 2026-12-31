import Unified.DotTakeover.G04Laplace.G04WeightedL1MeanR2
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.Grid

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Measure S} [SFinite M]
    {B : Set Ω} {j q K : ℝ}

def weightedMean (P : Measure Ω) (B : Set Ω) (W : Ω → ℝ) (u : Ω × S → ℝ) (j : ℝ) (x : S) : ℝ :=
  (∫⁻ ω in B, ENNReal.ofReal (W ω * (u (ω,x))^j) ∂P).toReal

theorem weightedMean_meas (W : Ω → ℝ) (hW : Measurable W)
    (u : Ω × S → ℝ) (hu : Measurable u) : Measurable (weightedMean P B W u j) := by
  have h : Measurable (fun z : S × Ω => W z.2 * (u (z.2,z.1))^j) :=
    (hW.comp measurable_snd).mul ((hu.comp measurable_swap).pow_const _)
  exact (h.ennreal_ofReal.lintegral_prod_right' (ν:=P.restrict B)).ennreal_toReal

theorem weightedMean_integral_bound (W : Ω → ℝ) (hW : ∀ ω, W ω ∈ Icc (0:ℝ) 1)
    (u : Ω × S → ℝ) (hu : Measurable u) (hun : ∀ z, 0 ≤ u z)
    (hj : 0 ≤ j) (hq : j < q) (hK : 0 ≤ K) (x : S)
    (hm : (∫⁻ ω, ENNReal.ofReal ((u (ω,x))^q) ∂P) ≤ ENNReal.ofReal K) :
    (∫⁻ ω in B, ENNReal.ofReal (W ω * (u (ω,x))^j) ∂P) ≤ ENNReal.ofReal (1+K) := by
  have hZ : Measurable (fun ω => u (ω,x)) := hu.comp measurable_prodMk_right
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (W ω * (u (ω,x))^j) ∂P := setLIntegral_le_lintegral _ _
    _ ≤ _ := payoff_lintegral_bound hj hq hK (fun ω => hun _) hZ
      (fun ω => mul_le_of_le_one_left (Real.rpow_nonneg (hun _) _) (hW ω).2) hm

theorem weightedMean_bound (W : Ω → ℝ) (hW : ∀ ω, W ω ∈ Icc (0:ℝ) 1)
    (u : Ω × S → ℝ) (hu : Measurable u) (hun : ∀ z, 0 ≤ u z)
    (hj : 0 ≤ j) (hq : j < q) (hK : 0 ≤ K) (x : S)
    (hm : (∫⁻ ω, ENNReal.ofReal ((u (ω,x))^q) ∂P) ≤ ENNReal.ofReal K) :
    weightedMean P B W u j x ∈ Icc (0:ℝ) (1+K) := by
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  unfold weightedMean
  have h := weightedMean_integral_bound (B:=B) W hW u hu hun hj hq hK x hm
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal (by positivity))

theorem weightedMean_tendsto {W : ℕ → Ω → ℝ} {w : Ω → ℝ}
    (hW : ∀ n, Measurable (W n)) (hw : Measurable w)
    (hWn : ∀ n ω, W n ω ∈ Icc (0:ℝ) 1) (hwn : ∀ ω, w ω ∈ Icc (0:ℝ) 1)
    (u : Ω × S → ℝ) (hu : Measurable u) (hun : ∀ z, 0 ≤ u z)
    (hj : 0 ≤ j) (hq : j < q) (hK : 0 ≤ K) (x : S)
    (hm : (∫⁻ ω, ENNReal.ofReal ((u (ω,x))^q) ∂P) ≤ ENNReal.ofReal K)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => W n ω) atTop (𝓝 (w ω))) :
    Tendsto (fun n => weightedMean P B (W n) u j x) atTop (𝓝 (weightedMean P B w u j x)) := by
  have hZ : Measurable (fun ω => u (ω,x)) := hu.comp measurable_prodMk_right
  have hi := (integrable_q_moment hZ (fun ω => hun _) hK hm).1
  have hij : Integrable (fun ω => (u (ω,x))^j) P :=
    integrable_payoff_of_moment hj hq (hZ.pow_const j) (fun ω => Real.rpow_nonneg (hun _) _)
      (fun ω => hun _) (fun _ => le_rfl) hi
  have ht : Tendsto (fun n => ∫⁻ ω in B, ENNReal.ofReal (W n ω * (u (ω,x))^j) ∂P) atTop
      (𝓝 (∫⁻ ω in B, ENNReal.ofReal (w ω * (u (ω,x))^j) ∂P)) := by
    apply tendsto_lintegral_of_dominated_convergence (fun ω => ENNReal.ofReal ((u (ω,x))^j))
    · exact fun n => ((hW n).mul (hZ.pow_const _)).ennreal_ofReal
    · intro n
      exact ae_of_all _ fun ω => ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_left (Real.rpow_nonneg (hun _) _) (hWn n ω).2)
    · rw [← ofReal_integral_eq_lintegral_ofReal hij.restrict (ae_of_all _ fun ω => Real.rpow_nonneg (hun _) _)]
      exact ENNReal.ofReal_ne_top
    · filter_upwards [ae_restrict_of_ae hlim] with ω hw'
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hw'.mul_const _)
  have hb := weightedMean_integral_bound (B:=B) w hwn u hu hun hj hq hK x hm
  exact (ENNReal.continuousAt_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)).tendsto.comp ht

/-- Exact Fubini readout of the forward generator's spatial moment
pairing. Only the real deterministic-time q bound for a.e. x is used. -/
theorem forward_payoff_fubini (W : Ω → ℝ) (hW : Measurable W) (hWn : ∀ ω, W ω ∈ Icc (0:ℝ) 1)
    (u : Ω × S → ℝ) (hu : Measurable u) (hun : ∀ z, 0 ≤ u z)
    (G : S → ℝ) (hG : Measurable G) (hGi : Integrable G M) (hGn : ∀ x, 0 ≤ G x)
    (hj : 0 ≤ j) (hq : j < q) (hK : 0 ≤ K)
    (hm : ∀ᵐ x ∂M, (∫⁻ ω, ENNReal.ofReal ((u (ω,x))^q) ∂P) ≤ ENNReal.ofReal K) :
    (∫⁻ ω in B, ENNReal.ofReal (W ω) * ∫⁻ x, ENNReal.ofReal (G x*(u (ω,x))^j) ∂M ∂P) =
      ENNReal.ofReal (∫ x, G x*weightedMean P B W u j x ∂M) := by
  let f (z : Ω × S) := ENNReal.ofReal (G z.2)*ENNReal.ofReal (W z.1*(u z)^j)
  have hf : Measurable f := (hG.comp measurable_snd).ennreal_ofReal.mul
    (((hW.comp measurable_fst).mul (hu.pow_const _)).ennreal_ofReal)
  have hread (ω : Ω) : ENNReal.ofReal (W ω) * (∫⁻ x, ENNReal.ofReal (G x*(u (ω,x))^j) ∂M) =
      ∫⁻ x, f (ω,x) ∂M := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro x
    change ENNReal.ofReal (W ω)*ENNReal.ofReal (G x*(u (ω,x))^j) = ENNReal.ofReal (G x)*ENNReal.ofReal (W ω*(u (ω,x))^j)
    rw [ENNReal.ofReal_mul (hGn x),ENNReal.ofReal_mul (hWn ω).1]
    ac_rfl
  simp_rw [hread]
  rw [lintegral_lintegral_swap (μ:=P.restrict B) (ν:=M) (f:=fun ω x => f (ω,x)) hf.aemeasurable]
  let w := weightedMean P B W u j
  have hw := weightedMean_meas (P:=P) (B:=B) (j:=j) W hW u hu
  have hwi : Integrable (fun x => G x*w x) M := by
    apply (hGi.const_mul (1+K)).mono' (hGi.aestronglyMeasurable.mul hw.aestronglyMeasurable)
    filter_upwards [hm] with x hx
    have hb := weightedMean_bound (B:=B) W hWn u hu hun hj hq hK x hx
    change ‖G x*w x‖ ≤ (1+K)*G x
    rw [Real.norm_of_nonneg (mul_nonneg (hGn x) hb.1),mul_comm (1+K)]
    exact mul_le_mul_of_nonneg_left hb.2 (hGn x)
  rw [ofReal_integral_eq_lintegral_ofReal hwi (ae_of_all _ fun x => mul_nonneg (hGn x) ENNReal.toReal_nonneg)]
  apply lintegral_congr_ae
  filter_upwards [hm] with x hx
  have hb := weightedMean_integral_bound (B:=B) W hWn u hu hun hj hq hK x hx
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  change (∫⁻ ω in B, f (ω,x) ∂P) = ENNReal.ofReal (G x*w x)
  unfold f w weightedMean
  change (∫⁻ ω in B, ENNReal.ofReal (G x)*ENNReal.ofReal (W ω*(u (ω,x))^j) ∂P) = ENNReal.ofReal (G x*(∫⁻ ω in B, ENNReal.ofReal (W ω*(u (ω,x))^j) ∂P).toReal)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul (hGn x),ENNReal.ofReal_toReal hfin]

end G04.Dual.Grid
#print axioms G04.Dual.Grid.weightedMean_meas
#print axioms G04.Dual.Grid.weightedMean_integral_bound
#print axioms G04.Dual.Grid.weightedMean_bound
#print axioms G04.Dual.Grid.weightedMean_tendsto
#print axioms G04.Dual.Grid.forward_payoff_fubini
