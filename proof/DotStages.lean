import DotAveraged

/-! Obtaining tested processes and the prelimit averaged equation from
each actual solution. No terminal law or convergence of any Itô integral
is passed in. -/
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open Unified Unified.Local16 SheTheorem
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.PathSpace.DotFinite
open SHEClosed.Actual.PathSpace.Group08 Group17.StableArray
open SHEClosed.Actual.Limit DotIntegrals.Recorded G23.Fields G23.Coefficient
open scoped NNReal ENNReal G23.Coefficient.Parameters
noncomputable section
namespace DotIntegrals.Regularization
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
variable {m T : ℕ} {r : Parameters}
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F₀ : Filtration ℝ≥0 mΩ}
    {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)}
open Unified.Mild
open SHEClosed.Conditional (pairing averaged_identity RampLaws)
open SHEClosed.Actual (realRead L1Read LocalField Averaged Tests second flat flat_good
  realized_tests realized_white stable_limit_ramps gaussian_recovery stable_recovery
  rampAt ramp_agrees ramp_good horizon_ibp residual_int residual_cont)
open scoped BoundedContinuousFunction CompactlySupported

variable [∀ n, IsProbabilityMeasure (Pn n)] [IsProbabilityMeasure P]
    {X : ∀ n, Ωn n → Observed slabs m} {L : Ω → Observed slabs m}
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    {U : ∀ n, Fin m → Paths.Field (Ωn n)} {V : Fin m → Paths.Field Ω}
    {Hn : ∀ n, Noise (Ωn n)} {H : Noise Ω}
    {ρ : ErrorRate} {i : Fin m} {ν : ℕ → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ}
    {s : ℕ → Scheme r.a} {b : Scheme r.a}


theorem Realized.localField (h : Realized P F₀ L V) (i : Fin m) :
    LocalField P (V i) := by
  filter_upwards [ae_all_iff.mpr (h.density i)] with ω hw t
  obtain ⟨n,hn⟩ := exists_nat_ge t
  have ht : t ≤ ↑(n+1 : ℕ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact hn.trans (le_add_of_nonneg_right zero_le)
  have hμ : Clock.spaceTime t ≤ slabs n := by
    rw [slab_clock]
    exact Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ht))
      le_rfl) le_rfl
  have h1 : MemLp (ClockRoot.realField (V i) ω) 1 (Clock.spaceTime t) :=
    ((Lp.memLp (((L ω).1 i).val n).1).ae_eq (hw n)).mono_measure hμ
  have h2 : MemLp (ClockRoot.realField (V i) ω) 2 (Clock.spaceTime t) :=
    ((Lp.memLp (((L ω).1 i).val n).2).ae_eq
      ((G23.Fields.same ((L ω).1 i) n).symm.trans (hw n))).mono_measure hμ
  have he : (fun z => (SHEClosed.Weighted.field (V i) ω z : ℝ≥0∞)) =ᵐ[Clock.spaceTime t]
      (fun z => ‖ClockRoot.realField (V i) ω z‖ₑ) := by
    filter_upwards with z
    simp [SHEClosed.Weighted.field,ClockRoot.realField,Real.eNorm_eq_ofReal_abs]
  refine ⟨?_,?_⟩
  · rw [lintegral_congr_ae he]
    exact (memLp_one_iff_integrable.mp h1).hasFiniteIntegral
  · refine lt_of_eq_of_lt (lintegral_congr_ae (he.pow_const 2)) ?_
    change (∫⁻ z, ‖ClockRoot.realField (V i) ω z‖ₑ ^ (2:ℕ) ∂Clock.spaceTime t) < ∞
    rw [SHEClosed.Actual.PathSpace.norm_sq h2.aestronglyMeasurable]
    exact ENNReal.pow_lt_top h2.eLpNorm_lt_top

variable {Y : Paths.Process Ω} {γ a : ℝ} {v : Paths.Field Ω}

theorem initial_average (hd : Paths.WeakData P F₀ a μ Y v)
    (he : ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Gaussian.pair (Y t ω) f = Gaussian.pair μ f +
        1/2 * (∫ s in Ioc (0:ℝ) (t:ℝ), Gaussian.drift Y f ω s) +
        H t (flat f.toBoundedContinuousFunction) ω) : Averaged P μ v H := by
  intro f hf
  filter_upwards [he f hf,ae_all_iff.mpr (fun n : ℕ =>
    weak_current_pair hd n)] with ω hw hp
  have hc (g : ℝ → ℝ) : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
      Gaussian.pair (Y s.toNNReal ω) g = ∫ y, (v s.toNNReal ω y : ℝ) * g y := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards [ae_all_iff.mpr (fun n : ℕ =>
      (ae_restrict_iff' measurableSet_Ioc).mp (hp n))] with s hs hs'
    obtain ⟨n,hn⟩ := exists_nat_gt s
    rw [hs n ⟨hs',by simpa using hn.le⟩ g]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  filter_upwards [hc f,ae_restrict_mem measurableSet_Ioi] with t h1 ht
  have h2 := hw t.toNNReal
  rw [Real.coe_toNNReal _ (mem_Ioi.mp ht).le] at h2
  rw [← h1,h2]
  have hlap : Gaussian.drift Y f ω =ᵐ[volume.restrict (Ioc (0:ℝ) t)]
      fun s => ∫ y, (v s.toNNReal ω y : ℝ) * deriv (deriv f) y :=
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (hc _)
  rw [integral_congr_ae hlap]
  rfl

variable [F₀.IsComplete P] [F₀.IsRightContinuous]

theorem white_stage (ok : RootAux.Admissible 2 γ) (c : Scheme 2)
    {W : WhiteNoise P F₀} (hl : Realized P F₀ L V)
    (ha : (fun ω => (L ω).2) =ᵐ[P] packWhite ∘ whiteSheet W)
    (eq : ClockRoot.WhiteEquation W c γ μ Y (V i)) :
    ∃ H : Noise Ω, Tested (config ok) c whiteModulus P L i H ∧ Averaged P μ (V i) H := by
  obtain ⟨w,_⟩ := realized_white W c ok.power ok.sub (hl.pred i) (hl.localField i)
  refine ⟨w.noise,tested_white ok c hl ha w,initial_average eq.choose ?_⟩
  intro f hf
  have ht : Gaussian.IsTest f := ⟨hf,f.hasCompactSupport⟩
  obtain ⟨_,_,hk⟩ := eq.choose_spec f ht
  filter_upwards [hk] with ω hw t
  have hg : Good (flat f.toBoundedContinuousFunction) := flat_good f.toBoundedContinuousFunction
  simp only [Gaussian.Multiplier.noise,dite_eq_left hg]
  exact (hw t).2.2.2

theorem jump_stage {α : Stable.Index} (ok : RootAux.Admissible α.val γ) (c : Scheme α.val)
    {J : Stable.MarkedPRM α P F₀} (hl : Realized P F₀ L V)
    (ha : (fun ω => (L ω).2) =ᵐ[P] pack ∘ fullArray J .all)
    (eq : ClockRoot.MarkedEquation J c γ μ Y (V i)) :
    ∃ H : Noise Ω, Tested (config ok) c (jumpMod α) P L i H ∧ Averaged P μ (V i) H := by
  obtain ⟨I,hI,_⟩ := stable_limit_ramps J c ok.power ok.sub (hl.pred i) (hl.localField i)
  let Z : Noise Ω := fun t g => I g t
  have hZ : MarkedSignal J c γ (V i) Z := hI
  refine ⟨Z,tested_jump ok c hl (hl.localField i) ha hZ,initial_average eq.choose ?_⟩
  intro f hf
  have ht : Gaussian.IsTest f := ⟨hf,f.hasCompactSupport⟩
  obtain ⟨_,A,hA,hk⟩ := eq.choose_spec f ht
  have hu : ∀ᵐ ω ∂P, ∀ t, A t ω = Z t (flat f.toBoundedContinuousFunction) ω :=
    hA.unique (hI _ (flat_good f.toBoundedContinuousFunction)).1
  filter_upwards [hk,hu] with ω hw hu t
  rw [← hu t]
  exact (hw t).2.2.2

end DotIntegrals.Regularization
end
