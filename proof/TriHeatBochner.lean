import TriHeatRatio

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
variable {f g : ScalarField Ω} {S : ℝ≥0} {η : ℝ}

open scoped RealInnerProductSpace
variable {R : ℝ≥0} {W : WhiteNoise P F}

open Unified.Stable Unified.Theory10
variable {δ : Stable.Index} {D : MarkedPRM δ P F} {M : ℝ}
/-- Testing finite-measure subsets identifies the integral of a nonnegative
joint representative with the Hilbert-valued integral, without evaluation of
an L² element at a prescribed point. -/
theorem integral_rep {Ξ : Type*} [MeasurableSpace Ξ] {mξ : Measure Ξ} [SFinite mξ]
    (Y : Ξ → Conv.Space) (q : Ξ → (ℝ × ℝ) → ℝ) (hy : Integrable Y mξ)
    (hq : Measurable (Function.uncurry q)) (hp : ∀ ξ z, 0 ≤ q ξ z)
    (he : ∀ᵐ ξ ∂mξ, q ξ =ᵐ[Clock.spaceTime S] ⇑(Y ξ)) :
    ⇑(∫ ξ, Y ξ ∂mξ) =ᵐ[Clock.spaceTime S] fun z => ∫ ξ, q ξ z ∂mξ := by
  let : SigmaFinite (Clock.spaceTime S) := by rw [ClockRoot.strip_eq]; infer_instance
  let H := fun z => ∫⁻ ξ, ENNReal.ofReal (q ξ z) ∂mξ
  have hm : Measurable H := hq.ennreal_ofReal.lintegral_prod_left
  let V := ∫ ξ, Y ξ ∂mξ
  have hset (B : Set (ℝ × ℝ)) (hb : MeasurableSet B) (hfin : Clock.spaceTime S B < ∞) :
      (∫⁻ z in B, H z ∂Clock.spaceTime S) =
        ENNReal.ofReal (∫ z in B, V z ∂Clock.spaceTime S) ∧
      0 ≤ ∫ z in B, V z ∂Clock.spaceTime S := by
    have hK : MeasurableSet (ClockRoot.strip S) := measurableSet_Ioo.prod MeasurableSet.univ
    let : IsFiniteMeasure ((Clock.spaceTime S).restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    rw [ClockRoot.strip_eq,Measure.restrict_apply hb] at hfin
    let x : Conv.Space := indicatorConstLp 2 (hb.inter hK) hfin.ne (1:ℝ)
    have test (y : Conv.Space) :
        ⟪x,y⟫ = ∫ z in B, (y z : ℝ) ∂Clock.spaceTime S := by
      rw [ClockRoot.strip_eq,Measure.restrict_restrict hb]
      exact L2.inner_indicatorConstLp_one _ _ _
    have hh : ∀ᵐ ξ ∂mξ, (∫⁻ z in B, ENNReal.ofReal (q ξ z) ∂Clock.spaceTime S) =
        ENNReal.ofReal ⟪x,Y ξ⟫ ∧ 0 ≤ ⟪x,Y ξ⟫ := by
      filter_upwards [he] with ξ hx
      have ha : q ξ =ᵐ[(Clock.spaceTime S).restrict B] ⇑(Y ξ) := ae_restrict_of_ae hx
      have hi : IntegrableOn (fun z => Y ξ z) B (Clock.spaceTime S) :=
        ((Lp.memLp _).mono_measure (Measure.restrict_le_self.trans
          (LinearInputs16.time_le S))).integrable (by norm_num)
      rw [test,integral_congr_ae ha.symm]
      exact ⟨(ofReal_integral_eq_lintegral_ofReal (hi.congr ha.symm)
        (ae_of_all _ (hp ξ))).symm,integral_nonneg (hp ξ)⟩
    have hn := hh.mono fun _ e => e.2
    unfold H V
    rw [← lintegral_lintegral_swap (μ:=mξ) (ν:=(Clock.spaceTime S).restrict B)
      (f:=fun ξ z => ENNReal.ofReal (q ξ z)) hq.ennreal_ofReal.aemeasurable,
      lintegral_congr_ae (hh.mono fun _ e => e.1),
      ← ofReal_integral_eq_lintegral_ofReal (hy.const_inner x) hn,← test,← integral_inner hy]
    exact ⟨rfl,integral_nonneg_of_ae hn⟩
  have hb (z : ℝ × ℝ) : (∫ ξ, q ξ z ∂mξ) = (H z).toReal := by
    have hqz : Measurable (fun ξ => q ξ z) := hq.comp (measurable_prodMk_right (y:=z))
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ξ => hp ξ z)
      hqz.aestronglyMeasurable
  simp_rw [hb]
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro B _ hfin
    let : IsFiniteMeasure ((Clock.spaceTime S).restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    exact ((Lp.memLp V).mono_measure (Measure.restrict_le_self.trans
      (LinearInputs16.time_le S))).integrable (by norm_num)
  · intro B hx hfin
    exact integrable_toReal_of_lintegral_ne_top hm.aemeasurable
      ((hset B hx hfin).1.trans_ne ENNReal.ofReal_ne_top)
  · intro B hx hfin
    obtain ⟨e,hn⟩ := hset B hx hfin
    rw [integral_toReal hm.aemeasurable (ae_lt_top hm (e.trans_ne ENNReal.ofReal_ne_top)),
      e,ENNReal.toReal_ofReal hn]

end SHEUnified.TriHeat
end
