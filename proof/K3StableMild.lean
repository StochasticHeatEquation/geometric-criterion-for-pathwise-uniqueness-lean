import K3VectorTransfer
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Stable Unified.Theory10 Group13.Band Unified.Local19
open scoped NNReal ENNReal InnerProductSpace
namespace SHEUnified.K3.Cut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {a : Index} {T d : ℝ≥0} {f : AbsorptionSign.Test}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {H : ℝ≥0 → Ω → ℝ → E} {ι : Type*} [Countable ι]

open Group13.Absorbing
open scoped Unified.Conv
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM a P F} {γ : ℝ} {ξ : Ω → FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {g : Ω → ℝ → ℝ}

theorem stable_strip (hd : 0 < d) (sf : HasCompactSupport (⇑f))
    (nf : ∀ x, 0 ≤ f x) (h : Unified.Shift.JumpEvolution D γ ξ X u)
    (hg : ∀ᵐ w ∂P, Integrable (g w) ∧ 0 ≤ᵐ[volume] g w ∧
      (ξ w : Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (g w y))) :
    let B := remove a 0 d hd f.continuous sf nf
    let Q := P[|absent D B]
    letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure (absent_pos D B).ne'
    letI : IsProbabilityMeasure (completedLaw Q) := ⟨show Q univ = 1 from measure_univ⟩
    ∀ T : ℝ≥0,
      (∀ᵐ w ∂Q, (∫⁻ p, Clock.power u (a.val*γ) w p ∂Clock.spaceTime T) ≠ ∞) ∧
      ∃ J : ℝ≥0 → Ω → Conv.Space,
        (complete_driver D B).IsJump Conv.basis (Conv.integrand T γ u) 0 T J ∧
        ∀ᵐ w ∂Q, AbsorbedAt T γ (g w) (White.rate f d) u w (J T w) := by
  intro B Q T
  have hq : Q ≪ P := cond_absolutelyContinuous
  obtain ⟨M₀,hM,hR⟩ := h.mild T
  have hu := h.paths.predictable
  obtain ⟨J,hJ,hpair⟩ := vector_transfer hd sf nf Conv.basis
    (Conv.integrand_pred hu T γ) (h.conv_clock T) hM
  refine ⟨?_,J,hJ,?_⟩
  · filter_upwards [h.global_clock.filter_mono hq.ae_le] with w hw
    exact (hw T).ne
  filter_upwards [hR.filter_mono hq.ae_le,hpair,hg.filter_mono hq.ae_le] with w hw hJw gx
  obtain ⟨hi,heq⟩ := hJw
  have hs := White.coord hu f d T w γ hi
  unfold src at heq
  have hw' := hw.2.2
  rw [Conv.spaceTime_eq] at hs hw'
  unfold AbsorbedAt
  rw [Conv.spaceTime_eq]
  rw [heq] at hw'
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst),hw',hs,
    ae_restrict_of_ae (Lp.coeFn_add (J T w) _)] with p ht ep es ea
  have pt : 0 < p.1 := ht.1
  simp only [Pi.add_apply] at ea
  change _ = HeatStart.evolve (ξ w) p.1 p.2 + _ at ep
  rw [ea,es,White.start_heat _ gx.1 gx.2.1 gx.2.2] at ep
  exact ep.trans (by rw [sub_eq_add_neg,add_assoc,add_comm (J T w p),Unified.Theory12.HAP.heat,if_neg pt.ne'];rfl)
#print axioms stable_strip
end SHEUnified.K3.Cut