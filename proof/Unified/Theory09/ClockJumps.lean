import Unified.Theory09.StableClockIto

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09
open ProbabilityTheory

open Laplace Clock
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {γ : ℝ} {f g : ℝ → ℝ}

variable {L R n : ℕ}


variable [F.IsComplete P] [F.IsRightContinuous]

theorem additive_jump (S : LocalSolution D γ μ X u) (L R : ℕ) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ p : Point, D.N ω {p} ≠ 0 →
      p.1 ≤ massStop (fun t => X t ω) T L →
      additiveClock a γ X u L R p.1 ω -
        Function.leftLim (fun t => additiveClock a γ X u L R t ω) p.1 =
        Real.exp (-beforeMark X (test R) ω p) *
          (Real.exp (-markField γ u (test R) ω p) - 1) := by
  have hf : Gaussian.IsTest (test R) := test_smooth R
  have hz := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  filter_upwards [S.paths.cadlag,projection_atoms S hf,rate_path S R,hz]
    with ω hx ha hw hzero T p hp ht
  have hpos : 0 < p.1 := lt_of_le_of_ne bot_le fun h => hp
    (measure_mono_null (singleton_subset_iff.mpr h.symm) hzero)
  have : (𝓝[<] p.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hpos⟩
  let Y := fun t => X t ω
  have hs (r : ℝ≥0) (hr : r ≤ p.1) : massStop Y r L = r := by
    rw [massStop_cap Y ((hr.trans ht).trans (massStop_le ..)) L,min_eq_right (hr.trans ht)]
  have hl : Continuous (laplace R) := (pair_cont hf).neg.rexp
  have hv := ((hl.tendsto _).comp (hx.tendsto_nhdsLT_leftLim p.1)).sub_const
    (laplace R (X 0 ω))
  have hlim := hv.sub (drift_cont_left (hw p.1).2.2.1)
  have hc : Tendsto (fun t => additiveClock a γ X u L R t ω) (𝓝[<] p.1)
      (𝓝 (Real.exp (-beforeMark X (test R) ω p) - laplace R (X 0 ω) -
        clockCost a γ X u R ω p.1)) := by
    rw [← (hw p.1).2.2.2]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    change laplace R (X r ω) - laplace R (X 0 ω) - clockPrimitive _ r =
      clockIncrement a γ X u R (massStop Y r L) ω
    rw [hs _ (show r < p.1 from hr).le,(hw r).2.2.2]
    rfl
  rw [leftLim_eq_of_tendsto hc]
  change clockIncrement a γ X u R (massStop Y p.1 L) ω - _ = _
  rw [hs _ le_rfl,clockIncrement]
  change Real.exp (-atMark X (test R) ω p) - _ - _ - _ = _
  rw [ha p hp,neg_add,Real.exp_add]
  ring

theorem full_jump_mean (S : LocalSolution D γ μ X u) (T : ℝ≥0) (L R : ℕ) :
    let σ := fun ω => massStop (fun s => X s ω) T L
    let B := fun ω => noiseDrift (stableRate a) γ (fun s => X s ω) u ω R (σ ω)
    let J := markBill D.N σ (expAtom X u γ (test R))
    Integrable J P ∧ Integrable (fun ω => (B ω).toReal) P ∧
      (∫ ω, J ω ∂P) = ∫ ω, (B ω).toReal ∂P := by
  intro σ B J
  obtain ⟨C,hC,hD⟩ := test_second_bound
  obtain ⟨_,_,hb,hj⟩ := stable_noise_budget S hC (hD R) L T
  obtain ⟨hm,hn,hfin,he⟩ := mass_stop_compensation S T L R
  have hf : Gaussian.IsTest (test R) := test_smooth R
  have heq : J =ᵐ[P] fun ω => (jumpMass D X u γ (test R) ω (σ ω)).toReal := by
    filter_upwards [jumpMass_real S hf (test_nonneg R) σ] with ω hw
    rw [hw.2,ENNReal.toReal_ofReal hw.1]
  refine ⟨hj.congr heq.symm,hb,?_⟩
  rw [integral_congr_ae heq,integral_toReal hm (hfin.mono fun _ h => h.1),
    integral_toReal hn (hfin.mono fun _ h => h.2),he]

end Unified.Theory09
