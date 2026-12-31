import L38WhiteRead
import StoppedRead
import Unified.Laplace30.OrderRatePast

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory13.DC30

open Unified.Theory12 (sites SiteEquation zeroOutside seed site_nonneg)
open WhiteSite
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
  {n : ℕ} {ξ γ v : ℝ} {μ : Measure ℝ} {X J : ℝ≥0 → Ω → sites n → ℝ}

omit [F.IsComplete P] in
theorem WhiteSite.physical_past (hx : SiteEquation W μ v ξ γ X J) (w : State) :
    RatePast F (rateW ξ γ X w) := by
  have ha : Adapted F X := by
    intro t
    have h (i : sites n) : Measurable[F t] (fun ω => X t ω i) := hx.adapted i t
    let : MeasurableSpace Ω := F t
    exact measurable_pi_iff.mpr h
  have hc (ω : Ω) : Continuous (fun t => X t ω) := continuous_pi fun i => hx.cont ω i
  exact Unified.Laplace30.DualOrder.Site.rate_past (D := sites n) (X := X)
    ha (fun ω _ => (hc ω).continuousWithinAt)
    (Unified.Laplace30.DualOrder.Site.rate_map (sites n) (1/n) ξ γ 2 (fun _ => 1) w)

theorem WhiteSite.min_time (t : ℝ) (s : ℝ≥0) :
    (min t (s:ℝ)).toNNReal = min t.toNNReal s := by
  rcases le_total t (s:ℝ) with h|h
  · rw [min_eq_left h,min_eq_left (Real.toNNReal_le_iff_le_coe.mpr h)]
  · have hs := Real.toNNReal_mono h
    rw [Real.toNNReal_coe] at hs
    rw [min_eq_right h,min_eq_right hs,Real.toNNReal_coe]

/-- Construct the forward exponential data on the original probability space. -/
theorem white_forward_local (hn : 0 < n) (ht : 0 ≤ v) (hξ : 0 < ξ)
    (hg : 1/(2 : ℝ) ≤ γ) (hg' : γ < 1) (hx : SiteEquation W μ v ξ γ X J)
    {w : State} (hw : ∀ i ∈ sites n, 0 ≤ w i) :
    Nonempty (ForwardLocal P F (sites n) (1/n) ξ γ 2 (fun _ => 1) w v (cells X)) := by
  have hγ : 0 ≤ γ := by linarith
  let g := readW (sites n) (1/n) w (zeroOutside (sites n) (seed n μ))
  let G := fun t ω => readW (sites n) (1/n) w (cells X t ω)
  have hpos : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0:ℝ) v, ∀ i ∈ sites n, 0 ≤ cells X t ω i := by
    filter_upwards [site_nonneg hn ht hξ hγ hg'.le hx] with ω h t ht' i hi
    simpa [cells,zeroOutside,hi] using h t.toNNReal (Real.toNNReal_mono ht'.2) ⟨i,hi⟩
  have hG : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0:ℝ) v, 0 ≤ G t ω := by
    filter_upwards [hpos] with ω h t ht'
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i hi => mul_nonneg (h t ht' i hi) (hw i hi))
  have ha : ∀ᵐ ω ∂P, IntegrableOn (fun s => rateW ξ γ X w s ω) (Ioc 0 v) := by
    filter_upwards [hpos] with ω h
    exact (rate_integral hn hξ hγ hx.cont hw ht h).1
  obtain ⟨τ,hs,hc,hm⟩ := weighted_exp hn hγ hx w v.toNNReal g
  have cover : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, v ≤ (τ k ω : ℝ) := by
    filter_upwards [hc] with ω h
    filter_upwards [h] with k hk
    exact Real.toNNReal_le_iff_le_coe.mp hk
  let M := fun k t ω => Real.exp (-g - weightedJ w J (min t (τ k ω)) ω -
    clockW ξ γ X w (min t (τ k ω)) ω / 2)
  refine ⟨(physical_past hx w).local_of_stopped ha hG τ hs cover M hm
    (fun _ => ae_of_all _ fun _ _ => (Real.exp_pos _).le) ?_⟩
  intro k t htt
  filter_upwards [hpos,paired_equation hx w] with ω hp he
  let u := min t (τ k ω : ℝ)
  have hu : u ∈ Icc (0:ℝ) v :=
    ⟨le_min htt.1 (τ k ω).coe_nonneg,(min_le_left ..).trans htt.2⟩
  have hq := (rate_integral hn hξ hγ hx.cont hw (ω := ω) hu.1
    (fun s hs' => hp s ⟨hs'.1,hs'.2.trans hu.2⟩)).2
  have eqn := he u hu
  change Real.exp (-g - weightedJ w J (min t.toNNReal (τ k ω)) ω -
    clockW ξ γ X w (min t.toNNReal (τ k ω)) ω / 2) =
    Real.exp (-readW (sites n) (1/n) w (cells X u ω) - ∫ s in Ioc (0:ℝ) u, rateW ξ γ X w s ω)
  rw [eqn,hq,← min_time]
  dsimp only [u,g]
  congr 1
  ring

variable [IsFiniteMeasure μ]

/-- L22 original white forward identity without an external localization input. -/
theorem white_dynkin (hn : 0 < n) (ht : 0 < v) (hξ : 0 < ξ)
    (hg : 1/(2 : ℝ) ≤ γ) (hg' : γ < 1) (hx : SiteEquation W μ v ξ γ X J)
    {w : State} (hw : ∀ i ∈ sites n, 0 ≤ w i)
    {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ v) :
    (∫ t in Ioc a b, ∫ ω, action (sites n) (1/n) 2 (fun _ => 1) (exponent ξ γ 2)
      (cells X t ω) w ∂P) =
    (∫ ω, laplace (sites n) (1/n) (cells X b ω) w ∂P) -
      ∫ ω, laplace (sites n) (1/n) (cells X a ω) w ∂P := by
  obtain ⟨r⟩ := white_forward_local hn ht.le hξ hg hg' hx hw
  exact white_dynkin_of_local hn ht hξ hg hg' hx hw r h0 hab hb

end Unified.Theory13.DC30

namespace Unified.Laplace30.DualOrder
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}

/-- Instantiate the exact WhiteLocal of L34 on every grid k+2 and all original fields. -/
theorem white_local (W : WhiteNoise P F) (b : Fixed 2) {γ : ℝ}
    (a : Admissible 2 γ) (T : ℝ≥0) : WhiteLocal W b γ T := by
  intro k μ Z J hZ w hw
  exact Theory13.DC30.white_forward_local (Nat.succ_pos (k+1)) T.coe_nonneg
    b.pos a.power a.sub hZ hw

theorem white_dynkin_actual (W : WhiteNoise P F) (b : Fixed 2) {γ : ℝ}
    (a : Admissible 2 γ) {T : ℝ≥0} (ht : 0 < T) (k : ℕ) :
    WhiteDynkin W (k+2) b.ξ γ T :=
  (white_local W b a T).dynkin a ht k

end Unified.Laplace30.DualOrder
