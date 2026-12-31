import FarPair
import FarScale
import FarDrivers
open MeasureTheory Filter Set Group06.Disjoint
open scoped ENNReal NNReal
noncomputable section
namespace FarPair
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s v T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ}

theorem condMart (hsv : s ≤ v) (hvt : v ≤ T)
    (hm : Martingale (fun t : Icc s T => X t.val) (interval F s T) P)
    (hn : ∀ t ∈ Icc s T, 0 ≤ᵐ[P] X t) :
    (fun w => ENNReal.ofReal (X v w)) =ᵐ[P]
      condLExp (F v) P (fun w => ENNReal.ofReal (X T w)) := by
  let l : Icc s T := ⟨v,hsv,hvt⟩
  let r : Icc s T := ⟨T,hsv.trans hvt,le_rfl⟩
  apply ae_eq_condLExp (F.le v) P _ (hm.1 l).measurable.ennreal_ofReal
  intro A hA
  rw [← ofReal_integral_eq_lintegral_ofReal (hm.integrable l).integrableOn
      (ae_restrict_of_ae (hn v l.property)),
    ← ofReal_integral_eq_lintegral_ofReal (hm.integrable r).integrableOn
      (ae_restrict_of_ae (hn T r.property))]
  exact congrArg ENNReal.ofReal (hm.setIntegral_eq (i:=l) (j:=r) (show l ≤ r from hvt) hA)

theorem condLocal (hsv : s ≤ v) (hvt : v ≤ T)
    (hxv : Measurable[F v] (X v)) (hm : LocalOn P F s T X)
    (hn : ∀ᵐ w ∂P, ∀ t ∈ Icc s T, 0 ≤ X t w) :
    condLExp (F v) P (fun w => ENNReal.ofReal (X T w)) ≤ᵐ[P]
      fun w => ENNReal.ofReal (X v w) := by
  obtain ⟨τ,_,ht,hs,he,hM⟩ := hm
  have h (n : ℕ) := condMart (P:=P) (F:=F) (X:=stoppedProcess X (τ n))
    hsv hvt (hM n) (by
      intro t h
      filter_upwards [hn] with w hw
      let q := min (t : WithTop ℝ≥0) (τ n w)
      have hq : q ≠ ⊤ := ((min_le_left ..).trans_lt (WithTop.coe_lt_top t)).ne
      apply hw
      change q.untopA ∈ Icc s T
      exact ⟨(WithTop.le_untopA_iff hq).mpr (le_min (WithTop.coe_le_coe.mpr h.1) (hs n w)),
        (WithTop.untopA_le_iff hq).mpr ((min_le_left ..).trans (WithTop.coe_le_coe.mpr h.2))⟩)
  have hb : Measurable[F v] (X v) → condLExp (F v) P (fun w => ENNReal.ofReal (X T w)) ≤ᵐ[P]
      fun w => ENNReal.ofReal (X v w) := by
    intro hx
    apply ae_le_of_ae_le_trim (hm:=F.le v)
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ:=P.trim (F.le v))
      (measurable_condLExp _ _ _)
    intro A hA _
    rw [setLIntegral_condLExp_trim (F.le v) _ _ hA,setLIntegral_trim (F.le v) hx.ennreal_ofReal hA]
    let B := fun n => {w | (v : WithTop ℝ≥0) ≤ τ n w}
    have bm (n) : MeasurableSet[F v] (B n) := (ht n).measurableSet_ge v
    let f := fun n => (B n).indicator (fun w => ENNReal.ofReal (stoppedProcess X (τ n) T w))
    have hl : (fun w => ENNReal.ofReal (X T w)) =ᵐ[P.restrict A]
        fun w => liminf (fun n => f n w) atTop := by
      filter_upwards [ae_restrict_of_ae he] with w hw
      apply Eq.symm
      apply Tendsto.liminf_eq
      apply tendsto_const_nhds.congr'
      filter_upwards [hw] with n hw'
      have hwB : w ∈ B n := (WithTop.coe_le_coe.mpr hvt).trans hw'
      simp [f,hwB,stoppedProcess_eq_of_le hw']
    rw [lintegral_congr_ae hl]
    let r : Icc s T := ⟨T,hsv.trans hvt,le_rfl⟩
    refine (lintegral_liminf_le' (f:=f) (fun n =>
      (((hM n).integrable r).aemeasurable.ennreal_ofReal.indicator
        (F.le v _ (bm n))).restrict)).trans ?_
    apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards with n
    unfold f
    rw [setLIntegral_indicator (F.le v _ (bm n)),
      ← setLIntegral_condLExp (F.le v) P _ ((bm n).inter hA),
      lintegral_congr_ae (ae_restrict_of_ae (h n).symm),
      ← setLIntegral_indicator (F.le v _ (bm n))]
    apply lintegral_mono
    intro w
    by_cases hw : w ∈ B n
    · rw [indicator_of_mem hw]
      exact le_of_eq (congrArg ENNReal.ofReal (stoppedProcess_eq_of_le hw))
    · simp [hw]
  exact hb hxv

#print axioms condLocal
#print axioms condMart
end FarPair
