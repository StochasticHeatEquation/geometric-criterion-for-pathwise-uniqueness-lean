import Unified.DotTakeover.SampleUpperRead
import Unified.DotTakeover.SampleUpperJoint
import Unified.DotTakeover.SampleUpperCenterAny
import Unified.DotTakeover.SampleUpperBracketENN
import DotBias6.Low
set_option maxHeartbeats 600000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.SampleUpper
open Unified.DotTakeover.Occupation
open Unified.DotTakeover.EarlyWindow (sampleTimes sampleCenters)
open Strong (Fixed)
open G23.JointLaw (Joint WhiteData MarkedData WhiteLaw MarkedLaw)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

theorem actual_read_data {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] {a : ℝ} {μ ν : FM} {X Y : Paths.Process Ω} {ux uy : Paths.Field Ω}
    (dx : Paths.WeakData P F a μ X ux) (dy : Paths.WeakData P F a ν Y uy)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure)
    {Q : Measure Ω} [IsProbabilityMeasure Q] (hQP : Q≪P)
    {h u k bstar H0 c0 C0 C1 R0 : ℝ} (hu : 0<u) (hH : 1≤H0) (Δ : ℝ≥0) (J : ℕ) :
    let A := readSum Q X Y h u k bstar H0 c0 C0 C1 R0 Δ J
    let E := readEarly Q Y h u k H0 c0 C0
    Measurable A ∧ Measurable E ∧ (∀ p, 0≤A p ∧ A p≤J) ∧ ∀ p, 0≤E p ∧ E p≤1 := by
  intro A E
  obtain ⟨X',Y',Z',_,my,mz,hEq⟩ := actual_joint_version dx dy ho
  have hae : ∀ᵐ w ∂Q, ∀ t, Y' t w=Y t w ∧ Z' t w=gapState X Y t w :=
    (hEq.filter_mono hQP.ae_le).mono fun w hw t => (hw t).2
  obtain ⟨hA,hE⟩ := read_version_eq hae h u k bstar H0 c0 C0 C1 R0 Δ J
  change A = _ at hA
  change E = _ at hE
  rw [hA,hE]
  refine ⟨versionReadSum_meas my mz hu hH Δ J,readEarly_version_meas my hu hH,fun p => versionReadSum_bounds Δ J p,?_⟩
  intro p
  exact ⟨measureReal_nonneg,by
    simpa [readEarly] using (measureReal_mono (subset_univ (earlySet Y' h u k H0 c0 C0 p.1 p.2)) (μ:=Q))⟩

def largeWeight {Ω : Type*} [MeasurableSpace Ω] (X Y : Paths.Process Ω)
    (h u k bstar H0 c0 C0 C1 R0 Cut : ℝ) (Δ : ℝ≥0) (J : ℕ) (t x : ℝ) (w : Ω) : ℝ :=
  let V := fun j ω => (piMass X Y (sampleTime (v0 h u t) Δ j) (Metric.ball x (R0*Real.sqrt u/2)) ω).toReal
  let I := fun j => earlySet Y h u k H0 c0 C0 t x ∩ goodSet Y h u k bstar C1 R0 Δ t x j
  firstWeightReal J (fun j => I j∩largeClass V Cut j) V w

def oscEvent {Ω : Type*} (X Y : Paths.Process Ω) (m0 h u t : ℝ) : Set Ω :=
  DotBias6.osc (ratio X Y m0) (v0 h u t) (vStar h u t) (Real.log 2)

def oscRead {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (X Y : Paths.Process Ω)
    (m0 h u R0 : ℝ) (p : ℝ×ℝ) : ℝ :=
  ∫ w in oscEvent X Y m0 h u p.1, (piMass X Y (vStar h u p.1) (Metric.ball p.2 (3*R0*Real.sqrt u/4)) w).toReal ∂Q

theorem oscAverage_eq {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    (X Y : Paths.Process Ω) (m0 : ℝ) {h u : ℝ} (hu : 0<u) (hh : h≤1/4) :
    (∫⁻ t in sampleTimes, ENNReal.ofReal (Q.real (oscEvent X Y m0 h u t))) =
      DotBias6.oscAverage Q (ratio X Y m0) (-h+2*u) (2*tau u) := by
  unfold DotBias6.oscAverage
  rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ:=volume))]
  change ∫⁻ t in sampleTimes, ENNReal.ofReal (Q.real (oscEvent X Y m0 h u t)) = _
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet sampleTimes)] with t ht
  have hpos : 0≤ t-h+2*u := by have := ht.1; linarith
  have hτ := tau_pos hu
  have hv0 : v0 h u t = (t+(-h+2*u)).toNNReal := by unfold v0; congr 1; ring
  have hvStar : vStar h u t = (t+(-h+2*u)+2*tau u).toNNReal := by
    unfold vStar v0
    rw [← Real.toNNReal_add hpos (by positivity)]
    congr 1; ring
  rw [ofReal_measureReal (measure_ne_top Q _),oscEvent,hv0,hvStar]

theorem white_sample_upper_bracket (b : Fixed 2) {γ : ℝ} (hγ : RootAux.Admissible 2 γ)
    {K : FM → ProbabilityMeasure (Joint WhiteData)}
    (huQ : ∀ μ R, WhiteLaw.{0} b.regular γ μ R → R = K μ)
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {X Y : Paths.Process Ω} {ux uy : Paths.Field Ω} {μ ν : FM}
    (solX : WhitePath W b.scheme γ μ X ux) (solY : WhitePath W b.scheme γ ν Y uy)
    {m0 : ℝ} (hm0 : 0 < m0)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure)
    (mart : Martingale (ratio X Y m0) F P)
    [IsProbabilityMeasure (Bias.law P (ratio X Y m0) 2)]
    (Δ : ℝ≥0) (J : ℕ) (hJ : 0 < J)
    {a bstar M h u k C C1 e R0 ζ A H0 c0 C0 Hcoef errHit OBound : ℝ}
    (ha : 1≤a) (hb : 0≤bstar) (hM : 0<M)
    (hu : 0<u) (hh : h≤1/4) (h4 : 4*u≤h)
    (hΔ : (Δ:ℝ)=(u^bstar)^(1/a)) (hD : (J:ℝ)*(Δ:ℝ) ≤ tau u)
    (hC : 0≤C) (hC1 : 0≤C1) (he : 0≤e) (hR0 : 8≤R0) (hζ : 0≤ζ)
    (hA : 0≤A) (hH0 : 1≤H0) (hHcoef : 0≤Hcoef) (hErr : 0≤errHit) (hOB : 0≤OBound)
    (hShort : ∀ x∈sampleCenters, ∀ i : ℕ, 0 < i → i ≤ J → ShortLaplace K ((i:ℝ≥0)*Δ) (u^bstar) (Metric.ball x (R0*Real.sqrt u/4)) a C e)
    (hLarge : ∀ t∈sampleTimes, ∀ j<J, (Bias.law P (ratio X Y m0) 2).real
      {w | u^bstar < obs (gapState X Y (sampleTime (v0 h u t) Δ j) w) univ} ≤ ζ)
    (hHit : ∀ t∈sampleTimes, ∀ x∈sampleCenters,
      let Q := Bias.law P (ratio X Y m0) 2
      (∫ w, largeWeight X Y h u k bstar H0 c0 C0 C1 R0 (A*u^bstar*(tau u)^(-a)) Δ J t x w ∂Q) ≤
        Hcoef*oscRead Q X Y m0 h u R0 (t,x)+errHit)
    (hOsc : DotBias6.oscAverage (Bias.law P (ratio X Y m0) 2) (ratio X Y m0) (-h+2*u) (2*tau u) ≤ ENNReal.ofReal OBound) :
    let Q := Bias.law P (ratio X Y m0) 2
    bracket (readSum Q X Y h u k bstar H0 c0 C0 C1 R0 Δ J) ≤
      (1+Real.exp (C1+1)*C)*(1+Real.log J)*
        (A*u^bstar*(tau u)^(-a)*bracket (readEarly Q Y h u k H0 c0 C0)+
          Hcoef*(2*(3*R0*Real.sqrt u/4))*OBound+errHit)+
      2*(Real.exp (C1+1)*tailConstant ha hb hM*u^M+(J:ℝ)^2*(Real.exp (C1+1)*u^bstar*e*m0⁻¹+ζ)) := by
  intro Q
  let S := readSum Q X Y h u k bstar H0 c0 C0 C1 R0 Δ J
  let E := readEarly Q Y h u k H0 c0 C0
  let O := oscRead Q X Y m0 h u R0
  let Oprob := fun t => Q.real (oscEvent X Y m0 h u t)
  let coef := (1+Real.exp (C1+1)*C)*(1+Real.log J)
  let Cut := A*u^bstar*(tau u)^(-a)
  let errOcc := 2*(Real.exp (C1+1)*tailConstant ha hb hM*u^M+(J:ℝ)^2*(Real.exp (C1+1)*u^bstar*e*m0⁻¹+ζ))
  have hQP : Q≪P := withDensity_absolutelyContinuous _ _
  obtain ⟨mS,mE,hS,hE⟩ := actual_read_data solX.data solY.data ho hQP (h:=h) (k:=k) (bstar:=bstar)
    (c0:=c0) (C0:=C0) (C1:=C1) (R0:=R0) hu hH0 Δ J
  have hRad : 0≤3*R0*Real.sqrt u/4 := by positivity
  have hCut : 0≤Cut := mul_nonneg (mul_nonneg hA (Real.rpow_nonneg hu.le _)) (Real.rpow_nonneg (tau_pos hu).le _)
  have hcoef : 0≤coef := by
    have hl := Real.log_nonneg (show 1≤(J:ℝ) by exact_mod_cast hJ)
    dsimp [coef]; positivity
  have hOccErr : 0≤errOcc := by
    have hT := (tailConstant_bound ha hb hM).1
    dsimp [errOcc]; positivity
  have iO (t : ℝ) (_ : t∈sampleTimes) : IntegrableOn (fun x => O (t,x)) sampleCenters :=
    actual_center_event_integrable solX.data.adapted solY.data.adapted ho (vStar h u t) (oscEvent X Y m0 h u t) _
  have hOc (t : ℝ) (_ : t∈sampleTimes) :
    (∫ x in sampleCenters, O (t,x)) ≤ (2*(3*R0*Real.sqrt u/4))*Oprob t :=
    actual_center_event_bound_any solX.data.adapted solY.data.adapted ho (vStar h u t) (oscEvent X Y m0 h u t) hRad
  have hOint : (∫⁻ t in sampleTimes, ENNReal.ofReal (Oprob t)) ≤ ENNReal.ofReal OBound :=
    (oscAverage_eq X Y m0 hu hh).trans_le hOsc
  have hp (t : ℝ) (ht : t∈sampleTimes) (x : ℝ) (hx : x∈sampleCenters) :
      S (t,x) ≤ coef*(Cut*E (t,x)+Hcoef*O (t,x)+errHit)+errOcc := by
    let G := fun j => goodSet Y h u k bstar C1 R0 Δ t x j
    let E0 := earlySet Y h u k H0 c0 C0 t x
    have hmE := earlySet_meas solY.data.adapted (h:=h) (k:=k) (c0:=c0) (C0:=C0) (t:=t) (x:=x) hu hH0
    have hmG := goodSet_meas solY.data.adapted (h:=h) (k:=k) (bstar:=bstar) (C1:=C1) (R0:=R0) hu Δ t x
    have hwin : ∀ j<J, ∀ᵐ w ∂P, w∈G j → obs (Y (sampleTime (v0 h u t) Δ j) w) (Metric.ball x (R0*Real.sqrt u)) ≤ C1*u^bstar :=
      fun j _ => ae_of_all _ fun w hw => hw.1
    have hu' : u≤1 := by linarith
    have hT := sample_end hu (by linarith) h4 ht hD
    have hpoint := white_sample_upper_point b hγ huQ solX solY hm0 ho mart (v0 h u t) Δ J hJ hT
      ha hb hM hu hu' hΔ hC hC1 he hR0 hD hζ hCut x E0 hmE G hmG hwin (hShort x hx) (hLarge t ht)
    have hEq : S (t,x) = ∑ j ∈ Finset.range J, ∫ w in E0∩G j,
      (piMass X Y (sampleTime (v0 h u t) Δ j) (Metric.ball x (R0*Real.sqrt u/4)) w).toReal ∂Q := by
      unfold S readSum observation
      apply Finset.sum_congr rfl
      intro j _
      exact integral_indicator ((F.le _ _ hmE).inter (F.le _ _ (hmG j)))
    rw [hEq]
    let Lw := ∫ w, largeWeight X Y h u k bstar H0 c0 C0 C1 R0 Cut Δ J t x w ∂Q
    change (∑ j ∈ Finset.range J, ∫ w in E0∩G j, (piMass X Y (sampleTime (v0 h u t) Δ j) (Metric.ball x (R0*Real.sqrt u/4)) w).toReal ∂Q) ≤ coef*(Cut*E (t,x)+Lw)+errOcc at hpoint
    have hHit' : Lw ≤ Hcoef*O (t,x)+errHit := hHit t ht x hx
    have hsum : Cut*E (t,x)+Lw ≤ Cut*E (t,x)+Hcoef*O (t,x)+errHit := (add_le_add le_rfl hHit').trans_eq (by ring)
    exact hpoint.trans (add_le_add (mul_le_mul_of_nonneg_left hsum hcoef) le_rfl)
  exact integrate_two_class_lintegral mS mE hS hE hOB (fun _ => measureReal_nonneg) hOint iO hOc hcoef hCut hHcoef (by positivity) hErr hOccErr hp

theorem marked_sample_upper_bracket (δ : Stable.Index) (b : Fixed δ.val) {γ : ℝ} (hγ : RootAux.Admissible δ.val γ)
    {K : FM → ProbabilityMeasure (Joint MarkedData)}
    (huQ : ∀ μ R, MarkedLaw.{0} (α:=δ) b.regular γ μ R → R = K μ)
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : Stable.MarkedPRM δ P F} {X Y : Paths.Process Ω} {ux uy : Paths.Field Ω} {μ ν : FM}
    (solX : MarkedPath W b.scheme γ μ X ux) (solY : MarkedPath W b.scheme γ ν Y uy)
    {m0 : ℝ} (hm0 : 0 < m0)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure)
    (mart : Martingale (ratio X Y m0) F P)
    [IsProbabilityMeasure (Bias.law P (ratio X Y m0) 2)]
    (Δ : ℝ≥0) (J : ℕ) (hJ : 0 < J)
    {a bstar M h u k C C1 e R0 ζ A H0 c0 C0 Hcoef errHit OBound : ℝ}
    (ha : 1≤a) (hb : 0≤bstar) (hM : 0<M)
    (hu : 0<u) (hh : h≤1/4) (h4 : 4*u≤h)
    (hΔ : (Δ:ℝ)=(u^bstar)^(1/a)) (hD : (J:ℝ)*(Δ:ℝ) ≤ tau u)
    (hC : 0≤C) (hC1 : 0≤C1) (he : 0≤e) (hR0 : 8≤R0) (hζ : 0≤ζ)
    (hA : 0≤A) (hH0 : 1≤H0) (hHcoef : 0≤Hcoef) (hErr : 0≤errHit) (hOB : 0≤OBound)
    (hShort : ∀ x∈sampleCenters, ∀ i : ℕ, 0 < i → i ≤ J → ShortLaplace K ((i:ℝ≥0)*Δ) (u^bstar) (Metric.ball x (R0*Real.sqrt u/4)) a C e)
    (hLarge : ∀ t∈sampleTimes, ∀ j<J, (Bias.law P (ratio X Y m0) 2).real
      {w | u^bstar < obs (gapState X Y (sampleTime (v0 h u t) Δ j) w) univ} ≤ ζ)
    (hHit : ∀ t∈sampleTimes, ∀ x∈sampleCenters,
      let Q := Bias.law P (ratio X Y m0) 2
      (∫ w, largeWeight X Y h u k bstar H0 c0 C0 C1 R0 (A*u^bstar*(tau u)^(-a)) Δ J t x w ∂Q) ≤
        Hcoef*oscRead Q X Y m0 h u R0 (t,x)+errHit)
    (hOsc : DotBias6.oscAverage (Bias.law P (ratio X Y m0) 2) (ratio X Y m0) (-h+2*u) (2*tau u) ≤ ENNReal.ofReal OBound) :
    let Q := Bias.law P (ratio X Y m0) 2
    bracket (readSum Q X Y h u k bstar H0 c0 C0 C1 R0 Δ J) ≤
      (1+Real.exp (C1+1)*C)*(1+Real.log J)*
        (A*u^bstar*(tau u)^(-a)*bracket (readEarly Q Y h u k H0 c0 C0)+
          Hcoef*(2*(3*R0*Real.sqrt u/4))*OBound+errHit)+
      2*(Real.exp (C1+1)*tailConstant ha hb hM*u^M+(J:ℝ)^2*(Real.exp (C1+1)*u^bstar*e*m0⁻¹+ζ)) := by
  intro Q
  let S := readSum Q X Y h u k bstar H0 c0 C0 C1 R0 Δ J
  let E := readEarly Q Y h u k H0 c0 C0
  let O := oscRead Q X Y m0 h u R0
  let Oprob := fun t => Q.real (oscEvent X Y m0 h u t)
  let coef := (1+Real.exp (C1+1)*C)*(1+Real.log J)
  let Cut := A*u^bstar*(tau u)^(-a)
  let errOcc := 2*(Real.exp (C1+1)*tailConstant ha hb hM*u^M+(J:ℝ)^2*(Real.exp (C1+1)*u^bstar*e*m0⁻¹+ζ))
  have hQP : Q≪P := withDensity_absolutelyContinuous _ _
  obtain ⟨mS,mE,hS,hE⟩ := actual_read_data solX.data solY.data ho hQP (h:=h) (k:=k) (bstar:=bstar)
    (c0:=c0) (C0:=C0) (C1:=C1) (R0:=R0) hu hH0 Δ J
  have hRad : 0≤3*R0*Real.sqrt u/4 := by positivity
  have hCut : 0≤Cut := mul_nonneg (mul_nonneg hA (Real.rpow_nonneg hu.le _)) (Real.rpow_nonneg (tau_pos hu).le _)
  have hcoef : 0≤coef := by
    have hl := Real.log_nonneg (show 1≤(J:ℝ) by exact_mod_cast hJ)
    dsimp [coef]; positivity
  have hOccErr : 0≤errOcc := by
    have hT := (tailConstant_bound ha hb hM).1
    dsimp [errOcc]; positivity
  have iO (t : ℝ) (_ : t∈sampleTimes) : IntegrableOn (fun x => O (t,x)) sampleCenters :=
    actual_center_event_integrable solX.data.adapted solY.data.adapted ho (vStar h u t) (oscEvent X Y m0 h u t) _
  have hOc (t : ℝ) (_ : t∈sampleTimes) :
    (∫ x in sampleCenters, O (t,x)) ≤ (2*(3*R0*Real.sqrt u/4))*Oprob t :=
    actual_center_event_bound_any solX.data.adapted solY.data.adapted ho (vStar h u t) (oscEvent X Y m0 h u t) hRad
  have hOint : (∫⁻ t in sampleTimes, ENNReal.ofReal (Oprob t)) ≤ ENNReal.ofReal OBound :=
    (oscAverage_eq X Y m0 hu hh).trans_le hOsc
  have hp (t : ℝ) (ht : t∈sampleTimes) (x : ℝ) (hx : x∈sampleCenters) :
      S (t,x) ≤ coef*(Cut*E (t,x)+Hcoef*O (t,x)+errHit)+errOcc := by
    let G := fun j => goodSet Y h u k bstar C1 R0 Δ t x j
    let E0 := earlySet Y h u k H0 c0 C0 t x
    have hmE := earlySet_meas solY.data.adapted (h:=h) (k:=k) (c0:=c0) (C0:=C0) (t:=t) (x:=x) hu hH0
    have hmG := goodSet_meas solY.data.adapted (h:=h) (k:=k) (bstar:=bstar) (C1:=C1) (R0:=R0) hu Δ t x
    have hwin : ∀ j<J, ∀ᵐ w ∂P, w∈G j → obs (Y (sampleTime (v0 h u t) Δ j) w) (Metric.ball x (R0*Real.sqrt u)) ≤ C1*u^bstar :=
      fun j _ => ae_of_all _ fun w hw => hw.1
    have hu' : u≤1 := by linarith
    have hT := sample_end hu (by linarith) h4 ht hD
    have hpoint := marked_sample_upper_point δ b hγ huQ solX solY hm0 ho mart (v0 h u t) Δ J hJ hT
      ha hb hM hu hu' hΔ hC hC1 he hR0 hD hζ hCut x E0 hmE G hmG hwin (hShort x hx) (hLarge t ht)
    have hEq : S (t,x) = ∑ j ∈ Finset.range J, ∫ w in E0∩G j,
      (piMass X Y (sampleTime (v0 h u t) Δ j) (Metric.ball x (R0*Real.sqrt u/4)) w).toReal ∂Q := by
      unfold S readSum observation
      apply Finset.sum_congr rfl
      intro j _
      exact integral_indicator ((F.le _ _ hmE).inter (F.le _ _ (hmG j)))
    rw [hEq]
    let Lw := ∫ w, largeWeight X Y h u k bstar H0 c0 C0 C1 R0 Cut Δ J t x w ∂Q
    change (∑ j ∈ Finset.range J, ∫ w in E0∩G j, (piMass X Y (sampleTime (v0 h u t) Δ j) (Metric.ball x (R0*Real.sqrt u/4)) w).toReal ∂Q) ≤ coef*(Cut*E (t,x)+Lw)+errOcc at hpoint
    have hHit' : Lw ≤ Hcoef*O (t,x)+errHit := hHit t ht x hx
    have hsum : Cut*E (t,x)+Lw ≤ Cut*E (t,x)+Hcoef*O (t,x)+errHit := (add_le_add le_rfl hHit').trans_eq (by ring)
    exact hpoint.trans (add_le_add (mul_le_mul_of_nonneg_left hsum hcoef) le_rfl)
  exact integrate_two_class_lintegral mS mE hS hE hOB (fun _ => measureReal_nonneg) hOint iO hOc hcoef hCut hHcoef (by positivity) hErr hOccErr hp

end Unified.DotTakeover.SampleUpper
#print axioms Unified.DotTakeover.SampleUpper.actual_read_data
#print axioms Unified.DotTakeover.SampleUpper.white_sample_upper_bracket

#print axioms Unified.DotTakeover.SampleUpper.marked_sample_upper_bracket

