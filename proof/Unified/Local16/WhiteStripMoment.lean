import Unified.Local16.WhiteStripMomentEstimate

/-! Uniform short-strip moment under the actual Gaussian likelihood. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified.Conv
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Local16.WhiteStripMoment
open Unified.Local17.Short
open Theory05.Walsh.Shift

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P Q : Measure Ω} {T r : ℝ≥0} {D b γ q M K N : ℝ}
  {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
  {A : ℝ →ᵇ ℝ}

open Unified.Theory08.WhiteStrip

omit m in
theorem raw_le (D : ℝ) (hT : 0 < T) (hK : ‖A‖ ≤ K) (u : Paths.Field Ω) (ω : Ω) :
    Weighted.l2 T (weighted D u ω) ≤ ENNReal.ofReal (Real.exp K) *
      Weighted.l2 T (U D (Damped.rate A T) u ω) := by
  let c := ENNReal.ofReal (Real.exp K)
  have hf : c ≠ ∞ := ENNReal.ofReal_ne_top
  rw [Weighted.l2,Weighted.l2]
  trans (∫⁻ p, c^(2:ℝ) * U D (Damped.rate A T) u ω p ^ (2:ℝ) ∂Weighted.strip 0 T)^(1/2:ℝ)
  · apply ENNReal.rpow_le_rpow _ (by norm_num)
    apply lintegral_mono_ae
    filter_upwards [Control.strip_points T] with p hp
    have h : Damped.rate A T * p.1 ≤ K := by
      apply (mul_le_mul_of_nonneg_left hp.2.le (Damped.rate_nonneg A T)).trans
      rwa [Damped.rate,div_mul_cancel₀ _ (NNReal.coe_pos.mpr hT).ne']
    have he : 1 ≤ Real.exp K * Real.exp (-Damped.rate A T * p.1) := by
      rw [← Real.exp_add,Real.one_le_exp_iff,neg_mul]
      exact sub_nonneg.mpr h
    have hn : 0 ≤ Weighted.w D p * (u p.1.toNNReal ω p.2 : ℝ) :=
      mul_nonneg (heatKernel_nonneg _ _) (NNReal.coe_nonneg _)
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),weighted,U]
    unfold c
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    exact ENNReal.ofReal_le_ofReal ((le_mul_of_one_le_left hn he).trans_eq (by ring))
  · rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),← ENNReal.rpow_mul,
      show (2:ℝ)*(1/2) = 1 by norm_num,ENNReal.rpow_one]

def cost (D γ q M K : ℝ) := ENNReal.ofReal (Real.exp K) ^ q * bound D γ q M

theorem cost_ne (D M K : ℝ) (hg : 0 < γ) (hg' : γ < 1) (hq : 0 ≤ q) :
    cost D γ q M K ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq ENNReal.ofReal_ne_top)
    (bound_ne D M hg hg' hq)

end Unified.Local16.WhiteStripMoment

namespace Unified.Local16
open WhiteStripMoment Theory05.Walsh Theory05.Walsh.Shift
open Unified.Theory01.WhiteSuccess Unified.Theory08.WhiteStrip

universe w

/-- The constant is fixed before the probability space, coefficients, initial
state, height cutoff and duration. The conclusion is the Moment input of
Theory08.white_strip_error_bounds on its very same tilted law. -/
theorem white_weighted_strip_moment {D γ q M K : ℝ}
    (hd : D = 32 ∨ D = 128) (hg : 1/2 ≤ γ ∧ γ < 1) (hq : q ∈ Ioo (1:ℝ) 2) :
    ∃ L : ℝ, 0 < L ∧
    ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
      (W : WhiteNoise P F), Scalar W → ContinuousEnergy F P →
    ∀ (sol : Gaussian.Solution W γ μ X u), Gaussian.pair μ (heatKernel D) ≤ M →
    ∀ (A : ℝ →ᵇ ℝ) (hs : HasCompactSupport A), ‖A‖ ≤ K →
    ∀ (T : ℝ≥0) (N : ℝ), T ∈ Ioo (0:ℝ≥0) 1 → 0 < N →
      Moment (tilted W sol A hs N T) u D q L T := by
  have hd' : 4 ≤ D := by rcases hd with rfl|rfl <;> norm_num
  have hg₀ : 0 < γ := (by norm_num : (0:ℝ) < 1/2).trans_le hg.1
  have hq₀ := zero_le_one.trans hq.1.le
  let C := cost D γ q M K
  refine ⟨max 1 C.toReal,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro Ω m P pr F rc ic μ X u W sc reg sol hm A hs hk T N ht hn
  let Q := tilted W sol A hs N T
  have hT : (T:ℝ) < 1 := by exact_mod_cast ht.2
  obtain ⟨hq',hQ,_,hc,V,_,_,ht',J,L,_,hL,he⟩ := white_damped_walsh W sc reg sol A hs hn ht
  have : IsProbabilityMeasure Q := hq'
  have : F.IsComplete Q := hc
  have he' : ∀ᵐ ω ∂Q, Damped.Formula T hT.le μ u A N J L ω :=
    he.mono fun _ hw => hw.2.2
  have hx := R_exhaust sol hQ hd' hT (Damped.rate_nonneg A T)
  have hb := damped_bound hd' hT hg₀ hg.2 sol.paths.predictable hm hq.1.le hL he' hx
  have hf := ENNReal.rpow_ne_top_of_nonneg (x:=ENNReal.ofReal (Real.exp K)) hq₀ ENNReal.ofReal_ne_top
  unfold Moment
  trans C
  · refine le_trans ?_ (mul_le_mul_right hb (ENNReal.ofReal (Real.exp K) ^ q))
    rw [← lintegral_const_mul' _ _ hf]
    exact lintegral_mono fun ω => (ENNReal.rpow_le_rpow (raw_le D ht.1 hk u ω) hq₀).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ hq₀)
  · exact (ENNReal.ofReal_toReal (show C ≠ ∞ from cost_ne D M K hg₀ hg.2 hq₀)).symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_max_right ..))


/-- Discharge precisely the moment premise of the simultaneous error estimate. -/
theorem white_strip_estimates {D γ q K B M : ℝ} {S : Set ℝ}
    (hd : D = 32 ∨ D = 128) (hg : 1/2 ≤ γ ∧ γ < 1)
    (hq : q ∈ Ioo (1:ℝ) 2) (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
      (W : WhiteNoise P F), Scalar W → ContinuousEnergy F P →
    ∀ (sol : Gaussian.Solution W γ μ X u), Gaussian.pair μ (heatKernel D) ≤ M →
    ∀ (A : ℝ →ᵇ ℝ) (hs : Function.support A ⊆ S), ‖A‖ ≤ K →
    ∀ (T : ℝ≥0) (N : ℝ), T ∈ Ioo (0:ℝ≥0) 1 → 0 < N →
      let hc : HasCompactSupport A :=
        hS.of_isClosed_subset isClosed_closure (closure_minimal hs hS.isClosed)
      let Q := tilted W sol A hc N T
      ∃ _hq : IsProbabilityMeasure Q, Q ≪ P ∧ P ≪ Q ∧
        ∃ _hc : F.IsComplete Q, Paths.PathData Q F 2 μ X u ∧
          ∃ V : WhiteNoise Q F, V.value = Noise.value W (kernel A u γ N T) ∧
            ∀ φ : Mild.Family, Envelope D B T φ → Estimates V X u A φ T γ q N C := by
  obtain ⟨L,_,hL⟩ := white_weighted_strip_moment.{w} (M:=M) (K:=K) hd hg hq
  obtain ⟨C,hC,h⟩ := Theory08.white_strip_error_bounds.{w} (K:=K) (B:=B) (M:=M) (L:=L)
    hd hg hq hS
  refine ⟨C,hC,?_⟩
  intro Ω m P pr F rc ic μ X u W sc reg sol hm A hs hk T N ht hn hc Q
  exact h W sc reg sol hm A hs hk T N ht hn (hL W sc reg sol hm A hc hk T N ht hn)

end Unified.Local16
