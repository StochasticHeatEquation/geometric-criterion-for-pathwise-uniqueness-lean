import QZReorder

/-! Exact physical tensors and the order of integration in the original
distributional test. Coefficient integrability is furnished by the fixed tensor estimate. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped Topology NNReal ContDiff
namespace Unified.QuantZoom
open Gen.Par (PathData)
open Gen.Par.Physical (Test win atH lift boxVol cut posH)
set_option maxHeartbeats 500000
set_option maxRecDepth 8200
variable {Ω : Type} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {X : Paths.Process Ω} {D : PathData Ω}
    {α j k τ a : ℝ} {B : Polys} {φ : ℝ → ℝ}

def BoxAdjoint (r : Regime α j k) (B : Polys) (Q : Measure Ω)
    (D : PathData Ω) (ha : 0 < a) (τ : ℝ) (φ : ℝ → ℝ) : Prop :=
  (∫ p, r.par.adjoint B.suite τ (atH a p) (lift (tensor12 φ) p)
    (lift (tensorH12 φ) p) (lift (tensorT12 φ) p) (lift (tensorXX12 φ) p)
    ((win r.par D ha).now p) ∂boxVol Q D.T 1 a 2) ≤ 0

theorem test_of_box {r : Regime α j k} (ha : 0 < a) (rd : IsSFiniteKernel D.m ∧ D.T = 4 ∧ ∀ᵐ o ∂Q, Gen.Par.Physical.Matches D X o)
    (hd : ContDiffOn ℝ ∞ φ (Ioi 0)) (sub : tsupport φ ⊆ Icc a 2)
    (joint : BoxAdjoint r B Q D ha τ φ) : R9Test r B Q X τ φ := by
  let : IsFiniteMeasure scales := ⟨by
    rw [scales,Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono Ioo_subset_Icc_self) isCompact_Icc.measure_lt_top⟩
  let : IsFiniteMeasure spatial := ⟨by
    rw [spatial,Measure.restrict_apply_univ]
    exact region_compact.measure_lt_top⟩
  obtain ⟨ica,icb,icc⟩ := fixed_coeff_l1 axes id measurable_id τ hd ha sub
  let : IsSFiniteKernel D.m := rd.1
  let W := actualWindow r D
  have ms : Measurable (atTime (Ω:=Ω)) := measurable_fst.snd.fst
  have mx : Measurable (atCentre (Ω:=Ω)) := measurable_fst.snd.snd
  have read := (r.par.path_readable D Prod.snd atTime atScale atCentre atScale_pos
    measurable_snd ms atScale_meas mx).1
  refine ⟨W.now,read,?_,ica,icb,icc,?_⟩
  · filter_upwards with h
    filter_upwards with y
    filter_upwards [rd.2.2] with o hw
    intro hh
    change r.par.stateAt (D.m (y.1,o)) (atScale ((h,y),o)) y.2 (atScale_pos _) = _
    simp only [hw y.1,atScale,safe,ite_eq_left hh]
  let f := fun z : Axes × Ω => r.par.adjoint B.suite τ z.1.1 (φ z.1.1 * χ z.1.2)
      (deriv φ z.1.1 * χ z.1.2) (φ z.1.1 * χs z.1.2) (φ z.1.1 * χxx z.1.2) (W.now z)
  let g := fun p : Gen.Par.Physical.Point Ω => r.par.adjoint B.suite τ (atH a p)
      (lift (tensor12 φ) p) (lift (tensorH12 φ) p) (lift (tensorT12 φ) p)
      (lift (tensorXX12 φ) p) ((win r.par D ha).now p)
  have nz : ∀ z, f z ≠ 0 → z.1.1 ∈ Icc a 2 ∧ z.1.2.1 ∈ Icc (1:ℝ) 3 := by
    rintro ⟨⟨h,t,x⟩,o⟩ ne
    constructor
    · by_contra out
      have ph : φ h = 0 := by
        by_contra bad
        exact out (sub (subset_closure (show h ∈ Function.support φ from bad)))
      have dh : deriv φ h = 0 := by
        by_contra bad
        exact out (sub (tsupport_deriv_subset
          (subset_closure (show h ∈ Function.support (deriv φ) from bad))))
      exact ne (by simp [f,Gen.Par.adjoint,Gen.Par.weak,ph,dh])
    by_contra out
    obtain ⟨c,s,xx⟩ := off_time (t:=t) (x:=x) out
    exact ne (by simp [f,Gen.Par.adjoint,Gen.Par.weak,c,s,xx])
  have same : f =ᵐ[expanded Q a] (fun z => g (toBox z)) := by
    have good : ∀ᵐ z ∂expanded Q a, z.1.1 ∈ Ioc a 2 :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioc))
    filter_upwards [good] with z hz
    have hh := ha.trans hz.1
    have hh1 : atScale z = z.1.1 := ite_eq_left hh
    have hh2 : atH a (toBox z) = z.1.1 := ite_eq_left hh
    have state : W.now z = (win r.par D ha).now (toBox z) := by
      have aux (l : ℝ) (hl : 0 < l) (v : ℝ) (hv : 0 < v) (eq : l = v) :
          r.par.stateAt (D.m (z.1.2.1,z.2)) l z.1.2.2 hl =
          r.par.stateAt (D.m (z.1.2.1,z.2)) v z.1.2.2 hv := by
        subst v
        rfl
      exact aux _ (atScale_pos z) _ (Gen.Par.Physical.posH_pos ha z.1.1) (hh1.trans hh2.symm)
    dsimp only [f,g]
    rw [state,hh2]
    rfl
  have e : (∫ z, f z ∂axes.prod Q) = ∫ p, g p ∂boxVol Q D.T 1 a 2 := by
    rw [rd.2.1,extend_axes ha f nz,integral_congr_ae same]
    exact (to_box_preserving Q a).integral_comp' g
  exact e.trans_le joint

end Unified.QuantZoom
