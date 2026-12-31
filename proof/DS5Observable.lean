import DS5Translation

/-! Conditional Cameron--Martin formula for a measurable observable of the
    start and the very same driver array. The test uses every initial event. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real SheTheorem
open DS5.Box
open scoped NNReal ENNReal
namespace DS5.Gauss
set_option maxHeartbeats 2400000
variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
  {Ξ : Type*} [d : MeasurableSpace Ξ] {Z : Ω → Ξ} {X : Ω → ℝ}

theorem tilt_moment_of_standard (hm : G ≤ m) (mx : Measurable X)
    (hl : HasLaw X standard P)
    (hi : Indep (MeasurableSpace.comap X inferInstance) G P) (r : ℝ) :
    Integrable (fun ω => (tilt X ω)^r) P ∧
    P[(fun ω => (tilt X ω)^r) | G] =ᵐ[P] fun _ => normalMoment r := by
  have e : (fun ω => (tilt X ω)^r) =
      fun ω => exp (-r/2) * exp (r * X ω) := by
    funext ω
    rw [tilt,← Real.exp_mul,← Real.exp_add]
    congr 1
    ring
  have h1 : Integrable (fun ω => exp (r * X ω)) P := by
    have h : Integrable (fun x => exp (r*x)) (P.map X) := by
      rw [hl.map_eq]
      exact integrable_exp_mul_gaussianReal r
    exact h.comp_aemeasurable mx.aemeasurable
  have hX : Measurable[MeasurableSpace.comap X inferInstance] X := Measurable.of_comap_le le_rfl
  have ht : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
      (fun ω => (tilt X ω)^r) := ((tilt_meas (m:=MeasurableSpace.comap X inferInstance) hX).pow_const r).stronglyMeasurable
  refine ⟨by rw [e]; exact h1.const_mul _,?_⟩
  have ee : (∫ ω, (tilt X ω)^r ∂P) = normalMoment r := by
    rw [e,integral_const_mul]
    change exp (-r/2) * mgf X P r = _
    rw [mgf_gaussianReal hl,← exp_add,normalMoment,NNReal.coe_one]
    congr 1
    ring
  exact (condExp_indep_eq mx.comap_le hm ht hi).trans
    (ae_of_all _ fun _ => ee)


variable (W : WhiteNoise P F)
def original (Z : Ω → Ξ) (ω : Ω) := (Z ω,values W ω)
def changed (Z : Ω → Ξ) (ω : Ω) := (Z ω,plus W ω)

theorem original_meas (hz : Measurable[F 0] Z) : Measurable (original W Z) :=
  (hz.mono (F.le 0) le_rfl).prodMk (val_meas W)
theorem changed_meas (hz : Measurable[F 0] Z) : Measurable (changed W Z) :=
  (hz.mono (F.le 0) le_rfl).prodMk (plus_meas W)

theorem transfer_ae (hz : Measurable[F 0] Z) {p : Ξ × ArrayW → Prop}
    (hp : MeasurableSet {z | p z}) (h : ∀ᵐ ω ∂P, p (original W Z ω)) :
    ∀ᵐ ω ∂P, p (changed W Z ω) := by
  rw [← ae_map_iff (changed_meas W hz).aemeasurable hp]
  have e : P.map (changed W Z) =
      (P.withDensity (fun ω => ratio (coordinate W ω))).map (original W Z) := translated_law W hz
  rw [e,ae_map_iff (original_meas W hz).aemeasurable hp]
  exact (withDensity_absolutelyContinuous _ _).ae_le h

theorem weighted_read (hz : Measurable[F 0] Z) {H : Ξ × ArrayW → ℝ} (mh : Measurable H) :
    (∫ ω, H (changed W Z ω) ∂P) =
    ∫ ω, tilt (coordinate W) ω * H (original W Z ω) ∂P := by
  have e : P.map (changed W Z) =
      (P.withDensity (fun ω => ratio (coordinate W ω))).map (original W Z) := translated_law W hz
  rw [← integral_map (changed_meas W hz).aemeasurable mh.aestronglyMeasurable,e,
    integral_map (original_meas W hz).aemeasurable mh.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (show Measurable (fun ω => ratio (coordinate W ω)) from ratio_meas.comp (coordinate_meas W))
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ratio,tilt,ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul]

theorem pull_array (hz : Measurable[F 0] Z) {H : Ξ × ArrayW → ℝ} (mh : Measurable H)
    (iw : Integrable (fun ω => tilt (coordinate W) ω * H (original W Z ω)) P) :
    Integrable (fun ω => H (changed W Z ω)) P ∧
    P[(fun ω => H (changed W Z ω)) | F 0] =ᵐ[P]
      P[(fun ω => tilt (coordinate W) ω * H (original W Z ω)) | F 0] := by
  have e : P.map (changed W Z) =
      (P.withDensity (fun ω => ratio (coordinate W ω))).map (original W Z) := translated_law W hz
  have ii : Integrable (fun ω => H (changed W Z ω)) P := by
    apply (integrable_map_measure mh.aestronglyMeasurable (changed_meas W hz).aemeasurable).mp
    rw [e,integrable_map_measure mh.aestronglyMeasurable (original_meas W hz).aemeasurable,
      integrable_withDensity_iff_integrable_smul'
        (show Measurable (fun ω => ratio (coordinate W ω)) from ratio_meas.comp (coordinate_meas W))
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ratio,ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul]
    exact iw
  refine ⟨ii,ae_eq_condExp_of_forall_setIntegral_eq (F.le 0) iw
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable⟩
  intro A ha _
  let z := fun ω => (A.indicator (fun _ => (1:ℝ)) ω,Z ω)
  let L := fun p : (ℝ × Ξ) × ArrayW => p.1.1 * H (p.1.2,p.2)
  have mz : Measurable[F 0] z := (measurable_const.indicator ha).prodMk hz
  have ml : Measurable L := measurable_fst.fst.mul (mh.comp (measurable_fst.snd.prodMk measurable_snd))
  rw [setIntegral_condExp (F.le 0) ii ha,← integral_indicator (F.le 0 _ ha),
    ← integral_indicator (F.le 0 _ ha)]
  refine Eq.trans ?_ ((weighted_read W mz ml).trans ?_)
  · apply integral_congr_ae
    filter_upwards with ω
    by_cases hw : ω ∈ A <;> simp [L,z,changed,hw]
  · apply integral_congr_ae
    filter_upwards with ω
    by_cases hw : ω ∈ A <;> simp [L,z,original,hw]

#print axioms transfer_ae
#print axioms weighted_read
#print axioms pull_array
end DS5.Gauss
