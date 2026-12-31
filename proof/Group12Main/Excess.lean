import Group12Main.Original
import Unified.Local18.ActualSurvival
import Unified.Theory09.OrderedPowerShortOrbit
import Group12Main.RootTransfer
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology NNReal ENNReal
open Unified.Local17 Unified.Local17.Physical Unified.Local18
open SHEClosed.Actual.Regularity Unified.Shift Unified.Shift.Endpoint
namespace SHEUnified.Group12.Increment
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X U Z : Paths.Process Ω} {δ : FM} {u v : Paths.Field Ω}
    {a b R d j C α γ : ℝ} {i : Option Stable.Index}

/-- When the original upper equation is written using the sum of
    the two left densities, its energy bound closes the expected
    root estimate for the excess driver at every finite horizon. -/
theorem excess_root [F.IsComplete P] [F.IsRightContinuous]
    {L : Local16.ClockRoot.Driver P F α} {B : ℝ≥0}
    (h : Local16.SchemePath L .power γ δ X (fun t ω y => u t ω y + v t ω y))
    (hb : δ.mass ≤ B) (ha : 0 < α) (hg : 0 ≤ γ) (T : ℝ≥0) :
    let D := fun ω (z : ℝ × ℝ) =>
      intensity (α*γ) (u z.1.toNNReal ω z.2) (v z.1.toNNReal ω z.2)
    let V := ∫⁻ ω, (∫⁻ z in RegularizedBounds.strip T, D ω z)^(1/α:ℝ) ∂P
    V ≤ Local16.ClockRoot.constant T α γ B ∧ V < ∞ := by
  have en := (Local16.regularized_bounds h hb).1.energy
  have q := (le_add_self.trans (en.bound T))
  have b := smaller_clock (P := P) (μ := volume.restrict (RegularizedBounds.strip T))
    (U := fun ω (z : ℝ × ℝ) => u z.1.toNNReal ω z.2)
    (V := fun ω (z : ℝ × ℝ) => v z.1.toNNReal ω z.2)
    (C := Local16.ClockRoot.constant T α γ B) ha hg q
  exact ⟨b,b.trans_lt (lt_top_iff_ne_top.mpr (en.finite T))⟩

theorem split_poles (p : PoleMeans P F X) (q : PoleMeans P F U)
    (h : ∀ᵐ ω ∂P, ∀ t, X t ω = U t ω + Z t ω) : PoleMeans P F Z := by
  intro n x
  obtain ⟨M,hm,mx⟩ := p n x
  obtain ⟨N,hn,nu⟩ := q n x
  refine ⟨M - N,hm.sub hn,?_⟩
  intro t ht
  filter_upwards [h,mx t ht,nu t ht] with ω eq e₁ e₂
  change HeatStart.evolve _ _ _ = M t ω - N t ω
  rw [← e₁,← e₂,eq t,eq_sub_iff_add_eq,add_comm]
  exact (integral_add_measure (HeatStart.slice_integrable (U t ω) (pole_pos n ht) x)
    (HeatStart.slice_integrable (Z t ω) (pole_pos n ht) x)).symm

/-- The actual excess (u+v)^j - u^j, not an equality with v^j. -/
def compensated (Z : Paths.Process Ω) (u v : Paths.Field Ω)
    (a b R α j : ℝ) (n : ℕ) (l : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ s in Ioc (0:ℝ) (t:ℝ),
    ENNReal.ofReal (Real.exp (-(l * backwardWindow Z a b R n s.toNNReal ω))) *
      ∫⁻ y : ℝ, ENNReal.ofReal (windowHeat (heatWindow a b R n) (stepTime n-s) y)^α *
        intensity j (u (1-stepTime n+s).toNNReal ω y) (v (1-stepTime n+s).toNNReal ω y)

lemma clock_le (Z : Paths.Process Ω) (u v : Paths.Field Ω) (a b R α : ℝ)
    (hj : 1 ≤ j) (n : ℕ) (l : ℝ) (t : ℝ≥0) (ω : Ω) :
    windowDrift Z v a b R α j n l t ω ≤ compensated Z u v a b R α j n l t ω :=
  integral_lower hj t (fun s => ENNReal.ofReal (Real.exp (-(l * backwardWindow Z a b R n s.toNNReal ω))))
    (fun s y => ENNReal.ofReal (windowHeat (heatWindow a b R n) (stepTime n-s) y)^α)
    (fun s => u (1-stepTime n+s).toNNReal ω)
    (fun s => v (1-stepTime n+s).toNNReal ω)

def clockTests (P : Measure Ω) (Z : Paths.Process Ω) (u v : Paths.Field Ω)
    (a b R d j C : ℝ) : Prop :=
  ∀ n i, let l := Unified.Local18.probe (barrier d j C n) i
    LaplaceTest (P.restrict (lives Z a b R d j C denseHeatGrid n))
      (backwardWindow Z a b R n) (compensated Z u v a b R (d+j) j n l)
      (stepTime n / 2).toNNReal l (d+j)

/-- The near law and the far law both use v, the density of the
    difference. Only the compensator uses u. -/
theorem excess_costs (q : PoleMeans P F Z) (h : Paths.PathData P F α δ Z v)
    (hr : 4 ≤ R) (hab : b-a = 1) (hd : 0 < d) (hj : 1 ≤ j) (hc : 0 < C)
    (price : clockFactor d * nearPrice R (d+j) j ≤ C)
    (tests : clockTests P Z u v a b R d j C) :
    SliceCosts P Z a b R d j C denseHeatGrid := by
  let g := denseHeatGrid
  have hp := nearLength_pos hr
  have hx := floorHeat_pos
  have hk : 0 ≤ nearPrice R (d+j) j := by unfold nearPrice; positivity
  refine ⟨nearPrice R (d+j) j,hk,price,?_⟩
  intro n
  obtain ⟨hi,hz⟩ := slices_integrable q h.adapted h.cadlag h.initial h.fixed a b R d j C g n
  have mw := near_weight_meas h.adapted h.cadlag a b R d j C g n
  have mf := field_meas h.predictable h.adapted h.cadlag a b R d j C g n
  have bound := near_mass q h.adapted h.initial h.fixed hr hab mw hz
  letI finite : IsFiniteMeasure (nearLaw P Z a b R d j C g n) :=
    ⟨bound.trans_lt ENNReal.ofReal_lt_top⟩
  have hf := near_field_nonneg mw hr v
  have supp := near_support mw
  have hm := liveHeat_nonneg P Z (lives Z a b R d j C g) a b R n
  have hb : 0 < barrier d j C n := by
    have := barrier_pos hc d j
    unfold barrier stepRatio
    positivity
  have quota (r : ℕ) :
      let l := Unified.Local18.probe (barrier d j C n) r
      let f := tilted (localHeat Z a b R n) (nearField Z v a b R n) j l
      Integrable f (nearLaw P Z a b R d j C g n) ∧
        (∫ z, f z ∂nearLaw P Z a b R d j C g n) ≤
          nearPrice R (d+j) j * liveHeat P Z (lives Z a b R d j C g) a b R n * l^(1-(d+j)) := by
    let l := Unified.Local18.probe (barrier d j C n) r
    let Q := P.restrict (lives Z a b R d j C g n)
    have hl : 0 < l := by unfold l Unified.Local18.probe; positivity
    have h₀ := (window_martingale q h.adapted h.initial h.fixed a b R n
      (lives_meas h.adapted a b R d j C g n)).integrable 0
    have hn (t) (_ : t ≤ (stepTime n / 2).toNNReal) : 0 ≤ᵐ[Q] backwardWindow Z a b R n t := by
      filter_upwards with ω
      change 0 ≤ backwardWindow Z a b R n t ω
      exact backward_nonneg ..
    have link := (near_drift Q Z v hr hd hj mw (mf.2 l)).trans
      (mul_le_mul_right (lintegral_mono (clock_le Z u v a b R (d+j) hj n l _)) _)
    have z := tilted_from_laplace hl hk h₀ hn (tests n r) (mf.2 l)
      (supp.mono fun _ hh => hh.1) hf link
    rw [backward_start] at z
    exact z
  have ij := weighted_clock hb (mul_nonneg hk hm) hd hj hf mf.1 supp quota
  have iv := near_integrable hj mf.1 hf ij.1
  refine ⟨hi,hz,_,finite,nearField Z v a b R n,farLaw P Z v a b R d j C g n,
    hf,mf.1,supp,quota,?_,far_law_support h.adapted h.predictable a b R d j C g n,
    far_integrable q h a b R d j C g n n,far_budget q h a b R d j C g n,
    split_budget q h hr iv⟩
  have nn (s) : 0 ≤ fullSlice P Z a b R d j C g n s :=
    integral_nonneg fun _ => backward_nonneg ..
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top bound).trans_eq
    (ENNReal.toReal_ofReal (integral_nonneg nn))

theorem excess_survival (q : PoleMeans P F Z) (h : Paths.PathData P F α δ Z v)
    (hr : 4 ≤ R) (hd : 0 < d) (hj : 1 ≤ j) (hc : 0 < C)
    (wide : Real.exp (-(R^2)/32) ≤ smallFee d)
    (price : clockFactor d * nearPrice R (d+j) j ≤ C)
    (tests : ∀ a b : ℝ, b-a = 1 → clockTests P Z u v a b R d j C) :
    singleSurvival P Z δ R (survivalPrice d j C) := by
  intro a b hab
  obtain ⟨s⟩ := steps_of_poles q h.adapted h.initial h.fixed hd hj hc ⟨by linarith,wide⟩
    (excess_costs q h hr hab hd hj hc price (tests a b hab))
  simpa only [survivalPrice,heatCharge,stepTime,pow_zero,Real.sqrt_one,mul_one] using
    thermal_survival hd hj hc h.initial ((h.adapted 1).mono (F.le _) le_rfl) s

end SHEUnified.Group12.Increment
end

#check SHEUnified.Group12.Increment.excess_root
#print axioms SHEUnified.Group12.Increment.excess_root
#check SHEUnified.Group12.Increment.split_poles
#print axioms SHEUnified.Group12.Increment.split_poles
#check SHEUnified.Group12.Increment.clock_le
#print axioms SHEUnified.Group12.Increment.clock_le
#check SHEUnified.Group12.Increment.clockTests
#print axioms SHEUnified.Group12.Increment.clockTests
#check SHEUnified.Group12.Increment.excess_costs
#print axioms SHEUnified.Group12.Increment.excess_costs
#check SHEUnified.Group12.Increment.excess_survival
#print axioms SHEUnified.Group12.Increment.excess_survival
