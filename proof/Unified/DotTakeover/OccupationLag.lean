import Unified.DotTakeover.OccupationProjection
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.Occupation
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
open G23.JointLaw (Joint)

section cut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] {X Y : Paths.Process Ω} {m0 : ℝ}
    (hm0 : 0 < m0) (hx : Adapted F X) (hy : Adapted F Y)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure)
    (mart : Martingale (ratio X Y m0) F P)
    {T : ℝ≥0} [IsProbabilityMeasure (Bias.law P (ratio X Y m0) T)]

include hm0 hx hy ho mart in
theorem split_cut_small {r t : ℝ≥0} (hrt : r ≤ t) (ht : t ≤ T)
    {η C1 : ℝ} (hη : 0 < η) (hC1 : 0 ≤ C1)
    {B B1 : Set ℝ} (hB : MeasurableSet B) (hB1 : MeasurableSet B1) (hsub : B ⊆ B1)
    {H G : Set Ω} (hH : MeasurableSet[F r] H) (hG : MeasurableSet[F t] G)
    (hwin : ∀ᵐ w ∂P, w∈G → obs (Y t w) B1 ≤ C1*η) :
    let Q := Bias.law P (ratio X Y m0) T
    (∫ w in H∩G, (piMass X Y t B w).toReal ∂Q) ≤
      m0⁻¹*(Real.exp (C1+1)*η)*(∫ w in H, laplace η B (Y t w)-laplace η B (X t w) ∂P) +
      Q.real {w | η < obs (gapState X Y t w) univ} := by
  intro Q
  let L := {w | η < obs (gapState X Y t w) univ}
  let U := H∩G
  let A := U\L
  have hL : MeasurableSet[F t] L :=
    measurableSet_lt measurable_const (gap_obs_meas hx hy ho t MeasurableSet.univ)
  have hU : MeasurableSet[F t] U := (F.mono hrt _ hH).inter hG
  have hA : MeasurableSet[F t] A := hU.diff hL
  have hL' : MeasurableSet L := F.le t _ hL
  have hU' : MeasurableSet U := F.le t _ hU
  have hA' : MeasurableSet A := F.le t _ hA
  have ie := pi_integrable hx hy ho (m0:=m0) t hB (T:=T)
  have hCut := small_mass_projection hm0 hx hy ho mart ht hη hC1 hB hB1 hsub hA
      (by filter_upwards [hwin] with w hw h; exact ⟨hw h.1.2,le_of_not_gt h.2⟩)
  have iY := laplace_integrable (Z:=Y t) hy.measurable hη hB (P:=P)
  have iX := laplace_integrable (Z:=X t) hx.measurable hη hB (P:=P)
  have hNon : 0 ≤ᵐ[P] fun w => laplace η B (Y t w)-laplace η B (X t w) := by
    filter_upwards [ho] with w hw
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
      (obs_mono (X t w) (Y t w) (hw t) B) hη.le)))
  have hAH : A ⊆ H := fun _ h => h.1.1
  have hEnlarge := setIntegral_mono_set (iY.sub iX).integrableOn (ae_restrict_of_ae hNon)
    (ae_of_all _ fun w h => hAH h)
  have hCut' := hCut.trans (mul_le_mul_of_nonneg_left hEnlarge (by positivity :
    0 ≤ m0⁻¹*(Real.exp (C1+1)*η)))
  have hLarge := pi_event_upper hx hy ho (m0:=m0) (T:=T) t hB (hU'.inter hL')
  have hLarge' := hLarge.trans (measureReal_mono (inter_subset_right : U∩L ⊆ L))
  have hcover : A ∪ (U∩L) = U := by
    ext w; simp [A,U,L] <;> tauto
  have hdisj : Disjoint A (U∩L) := by
    exact disjoint_left.mpr (fun w hw hw' => hw.2 hw'.2)
  change (∫ w in U, (piMass X Y t B w).toReal ∂Q) ≤ _
  rw [← hcover,setIntegral_union hdisj (hU'.inter hL') ie.integrableOn ie.integrableOn]
  exact add_le_add hCut' hLarge'

end cut

section restart
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] {X Y : Paths.Process Ω} {m0 : ℝ}
    (hm0 : 0 < m0) (hx : Adapted F X) (hy : Adapted F Y)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure)
    (mart : Martingale (ratio X Y m0) F P)
    {T : ℝ≥0} [IsProbabilityMeasure (Bias.law P (ratio X Y m0) T)]

include hm0 hx hy ho mart in
theorem integrated_restart_bound {E : Type} [MeasurableSpace E]
    (K : FM → ProbabilityMeasure (Joint E)) (r d : ℝ≥0) (hT : r+d ≤ T)
    {η C D a e q : ℝ} (hη : 0 < η) (hC : 0 ≤ C) (he : 0 ≤ e)
    (x : ℝ) {H : Set Ω} (hH : MeasurableSet[F r] H)
    (hX : (fun w => Fval K d η (Metric.ball x q) (X r w)) =ᵐ[P]
      P[(fun w => laplace η (Metric.ball x q) (X (r+d) w)) | F r])
    (hY : (fun w => Fval K d η (Metric.ball x q) (Y r w)) =ᵐ[P]
      P[(fun w => laplace η (Metric.ball x q) (Y (r+d) w)) | F r])
    (hSplit : ∀ U V : FM, V.toMeasure ≤ U.toMeasure →
      η*(Fval K d η (Metric.ball x q) V-Fval K d η (Metric.ball x q) U) ≤
      η*(C*(d:ℝ)^(-a)*obs (gap U V) (Metric.ball x (2*q))+e) +
      (2*Real.exp (-(q^2)/(4*D)))*obs (gap U V) univ) :
    let Q := Bias.law P (ratio X Y m0) T
    m0⁻¹*η*(∫ w in H, laplace η (Metric.ball x q) (Y (r+d) w)-
        laplace η (Metric.ball x q) (X (r+d) w) ∂P) ≤
      η*C*(d:ℝ)^(-a)*(∫ w in H, (piMass X Y r (Metric.ball x (2*q)) w).toReal ∂Q)+
      η*e*m0⁻¹ + (2*Real.exp (-(q^2)/(4*D)))*Q.real H := by
  intro Q
  let B := Metric.ball x q
  let A := Metric.ball x (2*q)
  let fX := fun w => Fval K d η B (X r w)
  let fY := fun w => Fval K d η B (Y r w)
  let gX := fun w => laplace η B (X (r+d) w)
  let gY := fun w => laplace η B (Y (r+d) w)
  have iX : Integrable gX P := laplace_integrable (Z:=X (r+d)) hx.measurable hη measurableSet_ball
  have iY : Integrable gY P := laplace_integrable (Z:=Y (r+d)) hy.measurable hη measurableSet_ball
  have ifX : Integrable fX P := integrable_condExp.congr hX.symm
  have ifY : Integrable fY P := integrable_condExp.congr hY.symm
  have hH' := F.le r H hH
  have hEqX : (∫ w in H, fX w ∂P) = ∫ w in H, gX w ∂P :=
    (setIntegral_congr_ae hH' (hX.mono fun w hw _ => hw)).trans (setIntegral_condExp (F.le r) iX hH)
  have hEqY : (∫ w in H, fY w ∂P) = ∫ w in H, gY w ∂P :=
    (setIntegral_congr_ae hH' (hY.mono fun w hw _ => hw)).trans (setIntegral_condExp (F.le r) iY hH)
  let Ctail := 2*Real.exp (-(q^2)/(4*D))
  have iA := gap_obs_integrable hm0 hx hy ho mart r (B:=A) measurableSet_ball
  have iM := gap_obs_integrable hm0 hx hy ho mart r (B:=univ) MeasurableSet.univ
  have hpt : ∀ᵐ w ∂P, η*(fY w-fX w) ≤ η*C*(d:ℝ)^(-a)*obs (gapState X Y r w) A+η*e+
      Ctail*obs (gapState X Y r w) univ := by
    filter_upwards [ho] with w hw
    have h := hSplit (X r w) (Y r w) (hw r)
    dsimp [fX,fY,A,B,Ctail]
    rw [show gap (X r w) (Y r w) = gapState X Y r w from rfl] at h
    exact h.trans_eq (by ring)
  have hi := integral_mono_ae (μ:=P.restrict H) ((ifY.sub ifX).const_mul η).integrableOn
    (((iA.const_mul (η*C*(d:ℝ)^(-a))).add (integrable_const (η*e))).add (iM.const_mul Ctail)).integrableOn
    (ae_restrict_of_ae hpt)
  change (∫ w in H, η*(fY w-fX w) ∂P) ≤ (∫ w in H, η*C*(d:ℝ)^(-a)*obs (gapState X Y r w) A+η*e+Ctail*obs (gapState X Y r w) univ ∂P) at hi
  have ia : Integrable (fun w => η*C*(d:ℝ)^(-a)*obs (gapState X Y r w) A) P := iA.const_mul _
  have iae : Integrable (fun w => η*C*(d:ℝ)^(-a)*obs (gapState X Y r w) A+η*e) P := ia.add (integrable_const _)
  have im : Integrable (fun w => Ctail*obs (gapState X Y r w) univ) P := iM.const_mul _
  rw [integral_const_mul,integral_sub ifY.integrableOn ifX.integrableOn,hEqY,hEqX,
    integral_add iae.integrableOn im.integrableOn,
    integral_add ia.integrableOn (integrable_const (η*e)).integrableOn,
    integral_const_mul,integral_const_mul,setIntegral_const,smul_eq_mul] at hi
  rw [integral_const_mul] at hi
  have hP : P.real H ≤ 1 := by simpa using (measureReal_mono (subset_univ H) : P.real H ≤ P.real univ)
  have hPe : P.real H*(η*e) ≤ η*e := by simpa using mul_le_mul_of_nonneg_right hP (mul_nonneg hη.le he)
  have hi' : η*((∫ w in H, gY w ∂P)-(∫ w in H, gX w ∂P)) ≤ η*C*(d:ℝ)^(-a)*(∫ w in H, obs (gapState X Y r w) A ∂P)+η*e+Ctail*(∫ w in H, obs (gapState X Y r w) univ ∂P) := by
    nlinarith only [hi,hPe]
  have hproj := project_pi_real hm0 hx hy ho mart ((show r≤r+d from le_self_add).trans hT)
    (B:=A) measurableSet_ball hH
  have hmass := event_mass hm0 ho mart ((show r≤r+d from le_self_add).trans hT) hH
  have h := mul_le_mul_of_nonneg_left hi' (inv_nonneg.mpr hm0.le)
  change m0⁻¹*η*(∫ w in H, gY w-gX w ∂P) ≤ _
  rw [integral_sub iY.integrableOn iX.integrableOn]
  calc
    _ = m0⁻¹*(η*((∫ w in H, gY w ∂P)-(∫ w in H, gX w ∂P))) := by ring
    _ ≤ _ := h
    _ = _ := by rw [hproj,hmass]; dsimp [Ctail]; ring

end restart
end Unified.DotTakeover.Occupation
#print axioms Unified.DotTakeover.Occupation.split_cut_small
#print axioms Unified.DotTakeover.Occupation.integrated_restart_bound

