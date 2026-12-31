import Unified.DotTakeover.JointSamplingFirst

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.JointSampling
open Unified.DotTakeover.Occupation (OriginalRelativeShort)
open Unified.DotTakeover.SampleUpper (ordinaryRealizedKernel innerTest)
open SHEG14.FirstHit (PaperGrid samplingUnit samplingTau samplingTau_eq samplingEta samplingDelta samplingCount meshSize)
open Unified.Local16.Window05 (massPower)
universe w

/-- Exact deterministic equality of all grid scalars in the L52 and
sample-upper/occupation readers; no dyadic offset or changed scale. -/
theorem same_grid_scalars (g : PaperGrid) (hD0 : 4≤g.D0) (a : ℝ) :
    let u := _root_.Unified.ManyLog.unitTime g.D0 g.i
    (g.q:ℝ)=u ∧
    g.η=_root_.Unified.ManyLog.eta g.bStar u ∧
    (g.τ:ℝ)=_root_.Unified.ManyLog.tau u ∧
    (g.Δ a:ℝ)=_root_.Unified.ManyLog.step a g.bStar u ∧
    g.J a=_root_.Unified.ManyLog.count a g.bStar u := by
  intro u
  have hq : (g.q:ℝ)=u := by
    simp [PaperGrid.q,samplingUnit,meshSize,u,_root_.Unified.ManyLog.unitTime,_root_.Unified.ManyLog.h]
  have hη : g.η=_root_.Unified.ManyLog.eta g.bStar u := by
    unfold PaperGrid.η samplingEta _root_.Unified.ManyLog.eta
    rw [hq]
  have hτ : (g.τ:ℝ)=_root_.Unified.ManyLog.tau u := by
    rw [PaperGrid.τ,samplingTau_eq,hq]
    rfl
  have hΔ : (g.Δ a:ℝ)=_root_.Unified.ManyLog.step a g.bStar u := by
    rw [Unified.DotTakeover.SampleUpper.paper_delta_eq g hD0 a,hq]
    rfl
  refine ⟨hq,hη,hτ,hΔ,?_⟩
  change ⌊(g.τ:ℝ)/(g.Δ a:ℝ)⌋₊ = _
  rw [hτ,hΔ]
  rfl

theorem same_mass_power (α γ : ℝ) :
    massPower α γ = _root_.Unified.ManyLog.exponentA α γ := rfl

/-- Directly expose the literal physical reader hypotheses of occupation,
hit oscillation and sample-upper, universally for every fixed grid, for
the one already-selected pair sequence. The very same deterministic e
simultaneously works for both tests, divided by the original m_n. -/
theorem selected_short_readers {α γ : ℝ} (adm : RootAux.Admissible α γ)
    (p : ℕ→ManyLog.Pair.{w} α γ) (D0 : ℝ≥0) {b R : ℝ}
    (h : SelectedShortRate adm p D0 b R) :
    ∃ C : ℝ, 1≤C ∧ ∃ e : ℕ→ℝ, (∀ n, 0≤e n) ∧
      Tendsto e atTop (𝓝 0) ∧ Tendsto (fun n=>e n/(p n).m) atTop (𝓝 0) ∧
      (∀ i, ∀ᶠ n in atTop,
        let g := PaperGrid.mk 0 i D0 b
        let Q := ordinaryRealizedKernel adm (p n).input (p n).coef
        ∀ x : ℝ, |x|≤2 → ∀ j : ℕ, 0<j → j≤g.J (massPower α γ) →
          OriginalRelativeShort (Q ((j:ℝ≥0)*g.Δ (massPower α γ))) (innerTest x R g.q b)
            ((j:ℝ)*(g.Δ (massPower α γ):ℝ)) (massPower α γ) C (e n)) ∧
      (∀ i, ∀ᶠ n in atTop,
        let Q := ordinaryRealizedKernel adm (p n).input (p n).coef
        ∀ t : ℝ≥0, ∀ x : ℝ, |x|≤2 →
        let gp := PaperGrid.mk t i D0 b
        ∀ j : Fin (gp.J (massPower α γ)),
          OriginalRelativeShort (Q (gp.T-gp.v (massPower α γ) j))
            (Unified.Hit27.test x R gp.q b) ((gp.T-gp.v (massPower α γ) j:ℝ≥0):ℝ)
            (massPower α γ) C (e n)) := by
  obtain ⟨C,hC,e,he,he0,hed,hh⟩ := h
  refine ⟨C,hC,e,he,he0,hed,?_,?_⟩
  · intro i
    filter_upwards [hh i] with n hn
    exact (pair_grid_rate adm (p n) D0 hn).1
  · intro i
    filter_upwards [hh i] with n hn
    exact (pair_grid_rate adm (p n) D0 hn).2

end Unified.DotTakeover.JointSampling
#print axioms Unified.DotTakeover.JointSampling.same_grid_scalars
#print axioms Unified.DotTakeover.JointSampling.same_mass_power
#print axioms Unified.DotTakeover.JointSampling.selected_short_readers

