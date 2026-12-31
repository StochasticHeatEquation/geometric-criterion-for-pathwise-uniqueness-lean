import QZR9State
import TQZAxes

/-! Disintegrate the R9 adjoint on the physical tensor test. The input
is a measurable version of the actual state, with R9's own coefficient
integrability and its signed conclusion. No bound on the physical
expectation or extra time regularity is assumed. -/
noncomputable section
open MeasureTheory Set SheTheorem
open scoped NNReal ContDiff
namespace Unified.QuantZoom
open Gen.Par (State Readable)
open Local17.Physical (Law powerIndex)
set_option maxHeartbeats 460000
set_option maxRecDepth 8192
universe v

abbrev scales : Measure ℝ := volume.restrict (Ioo (0:ℝ) 2)
abbrev spatial : Measure (ℝ × ℝ) := volume.restrict region
abbrev axes : Measure Axes := scales.prod spatial

variable {α j k τ : ℝ} {Ω : Type v} [m : MeasurableSpace Ω]
  {Q : Measure Ω} [IsProbabilityMeasure Q] {X : Paths.Process Ω}

def Matches (r : Regime α j k) (Q : Measure Ω) (X : Paths.Process Ω)
    (q : Axes × Ω → State) : Prop :=
  ∀ᵐ h ∂scales, ∀ᵐ p ∂spatial, ∀ᵐ w ∂Q, ∀ hh : 0 < h,
    q ((h,p),w) = r.par.stateAt (X p.1.toNNReal w : Measure ℝ) h p.2 hh

def R9Test (r : Regime α j k) (B : Polys) (Q : Measure Ω) (X : Paths.Process Ω)
    (τ : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∃ q : Axes × Ω → State, Readable q ∧ Matches r Q X q ∧
    Integrable (testA τ φ) axes ∧ Integrable (testB φ) axes ∧ Integrable (testF φ) axes ∧
    (∫ u, r.par.adjoint B.suite τ u.1.1 (φ u.1.1 * χ u.1.2)
      (deriv φ u.1.1 * χ u.1.2) (φ u.1.1 * χs u.1.2) (φ u.1.1 * χxx u.1.2)
      (q u) ∂axes.prod Q) ≤ 0

private theorem response_int (Q : Measure Ω) [IsProbabilityMeasure Q]
    (a : Axes → ℝ) (ha : Integrable a axes) (u : Axes × Ω → ℝ) (hu : Measurable u)
    {M : ℝ} (hm : ∀ p, |u p| ≤ M) :
    Integrable (fun x => a x * (∫ w, u (x,w) ∂Q)) axes := by
  have i := (Gen.Par.bounded_fubini axes Q a u ha hu hm).1.integral_prod_left
  simpa only [integral_const_mul] using i

private theorem state_expectations (r : Regime α j k) (B : Polys)
    (Q : Measure Ω) [IsProbabilityMeasure Q] (X : Paths.Process Ω)
    {h : ℝ} (hh : 0 < h) (p : ℝ × ℝ) (q : Ω → State)
    (hq : ∀ᵐ w ∂Q, q w = r.par.stateAt (X p.1.toNNReal w : Measure ℝ) h p.2 hh)
    (mψ : Measurable (fun w => r.par.psi B.suite (q w).z (q w).n))
    (mt : Measurable (fun w => r.par.test B.suite (q w).z (q w).n)) :
    (∫ w, r.par.psi B.suite (q w).z (q w).n ∂Q) = expected Q X α j k B h p ∧
    (∫ w, r.par.test B.suite (q w).z (q w).n ∂Q) =
      expected Q X α j k B h p - expectedH Q X α j k B.bB h p ∧
    (∫ w, r.par.H B.suite.F (q w).z ∂Q) = expectedH Q X α j k B.bF h p := by
  let ψ := fun w => r.par.psi B.suite (q w).z (q w).n
  let U := fun w => r.par.test B.suite (q w).z (q w).n
  obtain ⟨M,_,bd⟩ := r.par.bounded B.suite
  have bw (w : Ω) := bd _ (q w).nz _ (q w).prob
  have ip : Integrable ψ Q := (integrable_const M).mono' mψ.aestronglyMeasurable
    (ae_of_all _ fun w => (Real.norm_eq_abs _).trans_le (bw w).1)
  have it : Integrable U Q := (integrable_const M).mono' mt.aestronglyMeasurable
    (ae_of_all _ fun w => (Real.norm_eq_abs _).trans_le (bw w).2.1)
  have ep : (∫ w, ψ w ∂Q) = expected Q X α j k B h p := by
    apply integral_congr_ae
    filter_upwards [hq] with w hw
    unfold ψ
    rw [hw]
    exact now_psi r B hh _ _
  refine ⟨ep,?_,?_⟩
  · have e : expectedH Q X α j k B.bB h p = ∫ w, ψ w - U w ∂Q := by
      apply integral_congr_ae
      filter_upwards [hq] with w hw
      unfold U ψ
      rw [Gen.Par.test,sub_sub_cancel,hw,now_z]
      exact (par_H r B.bB _).symm
    rw [e,integral_sub ip it,← ep,sub_sub_cancel]
  apply integral_congr_ae
  filter_upwards [hq] with w hw
  rw [hw,now_z]
  exact par_H r B.bF _

theorem pair_of_r9 {r : Regime α j k} {B : Polys} {φ : ℝ → ℝ}
    (given : R9Test r B Q X τ φ) :
    Integrable (pairing (mainTerm Q X α j k B) (sourceTerm Q X α j k B) τ φ) scales ∧
    (∫ h, pairing (mainTerm Q X α j k B) (sourceTerm Q X α j k B) τ φ h ∂scales) ≤ 0 := by
  obtain ⟨q,hq,agree,ha,hb,hc,le⟩ := given
  let P := r.par
  let A := B.suite
  let u := fun z => P.psi A (q z).z (q z).n
  let t := fun z => P.test A (q z).z (q z).n
  let f := fun z => P.H A.F (q z).z
  let a := fun y => testA τ φ y * (∫ w, u (y,w) ∂Q)
  let b := fun y => testB φ y * (∫ w, t (y,w) ∂Q)
  let c := fun y => testF φ y * (∫ w, f (y,w) ∂Q)
  obtain ⟨mu,mt,mf⟩ := P.tests_meas A q hq
  obtain ⟨M,_,bd⟩ := P.bounded A
  have bw (z : Axes × Ω) := bd _ (q z).nz _ (q z).prob
  have ia : Integrable a axes := response_int Q _ ha u mu (M:=M) (fun z => (bw z).1)
  have ib : Integrable b axes := response_int Q _ hb t mt (M:=M) (fun z => (bw z).2.1)
  have ic : Integrable c axes := response_int Q _ hc f mf (M:=M) (fun z => (bw z).2.2.1)
  let g := fun y => a y + b y + c y
  have ig : Integrable g axes := (ia.add ib).add ic
  have sign : (∫ y, g y ∂axes) ≤ 0 :=
    (P.weak_expectation axes Q A q hq _ _ _ ha hb hc).symm.trans_le le
  have e : (fun h => ∫ p, g (h,p) ∂spatial) =ᵐ[scales]
      pairing (mainTerm Q X α j k B) (sourceTerm Q X α j k B) τ φ := by
    filter_upwards [agree,ae_restrict_mem measurableSet_Ioo,ia.prod_right_ae,
      ib.prod_right_ae,ic.prod_right_ae] with h match_h hh i₁ i₂ i₃
    have hp : 0 < h := hh.1
    have sections : ∀ᵐ p ∂spatial,
        a (h,p) = ((1+τ)*φ h+h*deriv φ h)*(χ p * expected Q X α j k B h p) ∧
        b (h,p)+c (h,p) = -(h*φ h) *
          (χs p*(expected Q X α j k B h p - expectedH Q X α j k B.bB h p) +
           (χxx p/2)*expectedH Q X α j k B.bF h p) := by
      filter_upwards [match_h] with p match_p
      have m : Measurable (fun w : Ω => ((h,p),w)) := measurable_const.prodMk measurable_id
      obtain ⟨j₁,j₂,j₃⟩ := state_expectations r B Q X hp p (fun w => q ((h,p),w))
        (match_p.mono (fun _ hq' => hq' hp)) (mu.comp m) (mt.comp m)
      change testA τ φ (h,p) * (∫ w, r.par.psi B.suite (q ((h,p),w)).z (q ((h,p),w)).n ∂Q) = _ ∧
        testB φ (h,p) * (∫ w, r.par.test B.suite (q ((h,p),w)).z (q ((h,p),w)).n ∂Q) +
        testF φ (h,p) * (∫ w, r.par.H B.suite.F (q ((h,p),w)).z ∂Q) = _
      rw [j₁,j₂,j₃]
      simp only [testA,testB,testF]
      constructor <;> ring
    change (∫ p, a (h,p)+b (h,p)+c (h,p) ∂spatial) = _
    simp_rw [add_assoc]
    have ibc : Integrable (fun y => b (h,y) + c (h,y)) spatial := i₂.add i₃
    rw [integral_add i₁ ibc,integral_congr_ae (sections.mono (fun _ e => e.1)),
      integral_congr_ae (sections.mono (fun _ e => e.2)),integral_const_mul,integral_const_mul]
    rw [neg_mul,← sub_eq_add_neg]
    rfl
  refine ⟨ig.integral_prod_left.congr e,?_⟩
  rw [← integral_congr_ae e,← integral_prod g ig]
  exact sign

end Unified.QuantZoom
