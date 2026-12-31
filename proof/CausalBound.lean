import CausalStop

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

open Unified.Stable
variable [F.IsComplete P] [F.IsRightContinuous] {α : Stable.Index} {N : MarkedPRM α P F}
    {I : Finset ℤ} {M : Model I} {x : Ω → State I} {s t T : ℝ≥0}
    {X Y : Ω → Unified.Theory11.Path I} {r : Ω → ℝ≥0} {K : ℝ} {S : Strip} {k : ℕ}

open Unified.Local16 (driver canonical_l1 cost_cover)
variable {b a : State I} {R : ℝ≥0 → Ω → ℝ} {H : Ω → ℝ≥0 → ℝ → ℝ}
    {G : Measure Stable.Point → ℝ} {C : ℝ}

open Unified.Stable.Laplace Unified.BridgeScale
variable {w : Measure Stable.Point × Stable.Point → ℝ}

theorem causal_bound (hw : CausalRate w)
    (hre : ∀ᵐ ω ∂P, ∀ p, driver H (ω,p) = w (N.N ω,p))
    (hi : Compensated N (driver H) R) (t : ℝ≥0) {A : Ω → ℝ} (hA : Integrable A P)
    (hl : ∀ᵐ ω ∂P, ∀ u ≤ t, 0 ≤ A ω + R u ω)
    (hg : Measurable G) (hp : ∀ ν, 0 ≤ G ν) (hb : ∀ ν, ‖G ν‖ ≤ C)
    (ho : ∀ᵐ p ∂intensity α, ∀ᵐ ω ∂P, G (N.N ω + Measure.dirac p) ≤ G (N.N ω)) :
    Integrable (fun ω => R t ω * G (N.N ω)) P ∧ (∫ ω, R t ω * G (N.N ω) ∂P) ≤ 0 := by
  let L := fun (n : ℕ) (ω : Ω) => R (min (costStop α (driver H) n ω) t) ω
  let g := fun ω => G (N.N ω)
  have hn : Measurable N.N := Measure.measurable_of_measurable_coe _ N.eval
  have hq {f : Ω → ℝ} (hf : Integrable f P) : Integrable (fun ω => f ω * g ω) P :=
    hf.mul_bdd (hg.comp hn).aestronglyMeasurable (ae_of_all _ fun ω => hb (N.N ω))
  let U := fun n ω => A ω * g ω + L n ω * g ω
  let B := fun ω => A ω * g ω + R t ω * g ω
  have hu (n) : Integrable (U n) P :=
    (hq hA).add (hq ((Local16.cost_martingale hi n).integrable t))
  have hpos (n) : 0 ≤ᵐ[P] U n := by
    filter_upwards [hl] with ω he
    unfold U L
    rw [← add_mul]
    exact mul_nonneg (he _ (min_le_right ..)) (hp _)
  have hB : 0 ≤ᵐ[P] B := by
    filter_upwards [hl] with ω he
    unfold B
    rw [← add_mul]
    exact mul_nonneg (he t le_rfl) (hp _)
  let c := ∫ ω, A ω * g ω ∂P
  have he (n) : (∫⁻ ω, ENNReal.ofReal (U n ω) ∂P) ≤ ENNReal.ofReal c := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hu n) (hpos n),show U n =
      (fun ω => A ω * g ω + L n ω * g ω) from rfl,integral_add (hq hA)
      (show Integrable (fun ω => L n ω * g ω) P from
        hq ((Local16.cost_martingale hi n).integrable t))]
    exact ENNReal.ofReal_le_ofReal (add_le_of_nonpos_right (causal_stopped hw hre hi t n hg hp hb ho))
  have hm (n) : AEMeasurable (fun ω => ENNReal.ofReal (U n ω)) P :=
    (hu n).aemeasurable.ennreal_ofReal
  have hle : (∫⁻ ω, ENNReal.ofReal (B ω) ∂P) ≤ ENNReal.ofReal c := by
    refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le' (u := atTop) hm).trans
      ((liminf_le_limsup).trans (limsup_le_of_le (h := Eventually.of_forall he))))
    filter_upwards [cost_cover hi t] with ω hc
    refine le_liminf_of_le (h := ?_)
    filter_upwards [hc] with n hn
    simp only [U,L,min_eq_right hn,B,le_refl]
  have hmB : AEStronglyMeasurable B P :=
    (hq hA).aestronglyMeasurable.add
      ((((Local16.driver_adapted hi t).mono (F.le _) le_rfl).mul (hg.comp hn)).aestronglyMeasurable)
  have intB : Integrable B P := by
    refine ⟨hmB,?_⟩
    apply lt_of_le_of_lt _ (hle.trans_lt ENNReal.ofReal_lt_top)
    apply lintegral_mono_ae
    filter_upwards [hB] with ω he
    rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg he]
  have hi' : Integrable (fun ω => R t ω * g ω) P :=
    (intB.sub (hq hA)).congr (ae_of_all _ fun ω => add_sub_cancel_left ..)
  rw [← ofReal_integral_eq_lintegral_ofReal intB hB] at hle
  have hc : 0 ≤ c := by
    have h₀ : 0 ≤ ∫ ω, U 0 ω ∂P := integral_nonneg_of_ae (hpos 0)
    unfold U at h₀
    rw [integral_add (hq hA) (show Integrable (fun ω => L 0 ω * g ω) P from
      hq ((Local16.cost_martingale hi 0).integrable t))] at h₀
    exact h₀.trans (add_le_of_nonpos_right (causal_stopped hw hre hi t 0 hg hp hb ho))
  unfold B at hle
  rw [integral_add (hq hA) hi'] at hle
  exact ⟨hi',le_of_add_le_add_left (a := c) (by
    rw [add_zero]
    exact (ENNReal.ofReal_le_ofReal_iff hc).mp hle)⟩

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.causal_bound
#print axioms Unified.Theory12.DC30.causal_bound
