import Unified.DotTakeover.SampleUpperFixed
import Unified.DotTakeover.SampleUpperLimit
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.SampleUpper
open Unified.DotTakeover.Occupation
open Unified.Local16.Window05 (k massPower)
open SHEG14.FirstHit (PaperGrid meshSize samplingUnit samplingUnit_pos samplingUnit_le_one samplingCount samplingTau_eq samplingEta_pos)
set_option maxHeartbeats 1500000

theorem paper_grid_exists {D0 : ℝ≥0} (hD0 : 4≤D0) {a b : ℝ} (ha : 1≤a) (hb : a<b) :
    let g := fun i : ℕ => PaperGrid.mk 0 i D0 b
    ; ∀ᶠ i : ℕ in atTop, (2 : ℕ) ≤ i ∧ 0 < (g i).J a ∧ 7 ≤ |Real.log ((g i).q:ℝ)| ∧
      tau ((g i).q:ℝ)*(((g i).q:ℝ)^b)^(1-1/a)/2 ≤ ((g i).J a:ℝ)*((g i).q:ℝ)^b ∧
      1+Real.log ((g i).J a:ℝ) ≤ (1+b/a)*bigL ((g i).q:ℝ) := by
  intro g
  have hu := samplingUnit_tendsto D0
  have hsmall : ∀ᶠ i : ℕ in atTop, (samplingUnit i D0:ℝ) ≤ Real.exp (-7) :=
    hu.eventually (ge_mem_nhds (Real.exp_pos _))
  filter_upwards [eventually_ge_atTop 2, eventual_grid_positive hD0 ha hb,hsmall] with i hi hj hs
  have hq : 0<((g i).q:ℝ) := NNReal.coe_pos.mpr (samplingUnit_pos i hD0)
  have hq1 : ((g i).q:ℝ)≤1 := by exact_mod_cast samplingUnit_le_one i hD0
  have hlog : Real.log ((g i).q:ℝ)≤ -7 := by
    have h := Real.log_le_log hq hs
    rwa [Real.log_exp] at h
  have hfloor : (g i).J a=⌊tau ((g i).q:ℝ)/((((g i).q:ℝ)^b)^(1/a))⌋₊ := by
    change samplingCount ((g i).q) b a = _
    unfold samplingCount
    rw [samplingTau_eq,← paper_delta_eq (g i) hD0 a]
    rfl
  have hJ : 0<(g i).J a := hj
  refine ⟨hi,hJ,?_,grid_denominator_log hq hq1 ha (by linarith) hJ hfloor⟩
  rw [abs_of_nonpos (by linarith : Real.log ((g i).q:ℝ)≤0)]
  linarith

theorem paperReadSum_bracket_nonneg {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (X Y : Paths.Process Ω)
    (g : PaperGrid) (α γ H0 c0 C0 C1 R : ℝ) :
    0≤bracket (paperReadSum Q X Y g α γ H0 c0 C0 C1 R) := by
  unfold bracket paperReadSum readSum
  exact integral_nonneg fun t => integral_nonneg fun x => Finset.sum_nonneg fun j hj =>
    integral_nonneg fun w => indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) _

theorem sample_upper_double_limit_exists
    {u : ℕ → ℝ} {J : ℕ → ℕ} {a b σ C K L0 : ℝ}
    (ha : 1≤a) (hb : 0≤b) (hC : 0≤C) (hK : 0≤K) (hL0 : 0≤L0)
    (hp1 : 0<b/a-a-1+σ) (hp2 : 0<1/2-b*(1-1/a))
    (hu : Tendsto u atTop (𝓝 0)) (hpos : ∀ᶠ i in atTop, 0<u i)
    (hgrid : ∀ᶠ i in atTop, 0<J i ∧ tau (u i)*((u i)^b)^(1-1/a)/2 ≤ (J i:ℝ)*(u i)^b ∧
      1+Real.log (J i:ℝ) ≤ L0*bigL (u i))
    (A : ℕ → ℕ → ℝ) (hA : ∀ i n, 0≤A i n)
    (hnum : ∀ᶠ i in atTop, ∃ e : ℕ→ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      A i n ≤ C*(1+Real.log (J i:ℝ))*((u i)^b*(tau (u i))^(-a)*(u i)^σ+Real.sqrt (u i)*tau (u i))+
        K*(1+Real.log (J i:ℝ))*(u i)^(3+b*(1-1/a))+e n) :
    Tendsto (fun i => limsup (fun n => A i n/((J i:ℝ)*(u i)^b)) atTop) atTop (𝓝 0) := by
  classical
  let pred (i : ℕ) (e : ℕ→ℝ) := Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      A i n ≤ C*(1+Real.log (J i:ℝ))*((u i)^b*(tau (u i))^(-a)*(u i)^σ+Real.sqrt (u i)*tau (u i))+
        K*(1+Real.log (J i:ℝ))*(u i)^(3+b*(1-1/a))+e n
  let e := fun i => if h : ∃ e, pred i e then Classical.choose h else fun _ => 0
  have hp : ∀ᶠ i in atTop, pred i (e i) := by
    filter_upwards [hnum] with i hi
    have hh : ∃ e, pred i e := hi
    simp only [e,dif_pos hh]
    exact Classical.choose_spec hh
  exact sample_upper_double_limit ha hb hC hK hL0 hp1 hp2 hu hpos hgrid A e hA
    (hp.mono fun i hi => hi.1) (hp.mono fun i hi => hi.2)

theorem paper_bstar_gt_a {a b σ : ℝ} (ha : 1≤a) (hσ : σ<1) (hp : 0<b/a-a-1+σ) : a<b := by
  have h : (1:ℝ)<b/a := by linarith
  have hh := (lt_div_iff₀ (by linarith : 0<a)).mp h
  simpa using hh

end Unified.DotTakeover.SampleUpper
#print axioms Unified.DotTakeover.SampleUpper.paper_grid_exists
#print axioms Unified.DotTakeover.SampleUpper.sample_upper_double_limit_exists

