import CMRecordEdit

/-! Mecke identity for the chosen mark and exact preservation of the
whole record law under a time-preserving intensity symmetry in B. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Unified.Theory11
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable {a : Index} (B : Window a)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {g : Measure Point → ℝ≥0∞} {f : Point → Point}

def test (g : Measure Point → ℝ≥0∞) (z : Point × Measure Point) :=
  if first B z.1 z.2 then g z.2 else 0

theorem test_meas (hg : Measurable g) : Measurable (test B g) :=
  Measurable.ite (first_meas B) (hg.comp measurable_snd) measurable_const

theorem test_value (ν : Measure Point) (g : Measure Point → ℝ≥0∞) :
    (∫⁻ p in B.carrier, test B g (p,ν) ∂ν) = if lead B ν then g ν else 0 := by
  have ht : (fun p => test B g (p,ν)) = (topSet B ν).indicator (fun _ => g ν) := by
    ext p
    by_cases hp : first B p ν
    · exact (ite_eq_left hp).trans (indicator_of_mem (show p ∈ topSet B ν from hp) (fun _ => g ν)).symm
    · exact (ite_eq_right hp).trans (indicator_of_notMem (show p ∉ topSet B ν from hp) _).symm
  have sub : topSet B ν ⊆ B.carrier := fun _ h => h.2.1
  rw [ht,lintegral_indicator (top_meas B ν),Measure.restrict_restrict (top_meas B ν),
    inter_eq_self_of_subset_left sub,lintegral_const]
  change g ν * chosen B ν univ = _
  by_cases h : lead B ν
  · rw [ite_eq_left h]
    obtain ⟨p,hp⟩ := h
    simp [chosen_single B hp]
  · rw [ite_eq_right h,chosen_none B h]
    simp

def row (g : Measure Point → ℝ≥0∞) (p : Point) :=
  ∫⁻ ω, test B g (p,D.N ω + Measure.dirac p) ∂P

theorem row_meas (hg : Measurable g) : Measurable (row B D g) := by
  unfold row
  apply Measurable.lintegral_prod_right
  exact (test_meas B hg).comp (measurable_fst.prodMk (Insertion.edited_meas D))

theorem leading_mecke (hg : Measurable g) :
    (∫⁻ ω, if lead B (D.N ω) then g (D.N ω) else 0 ∂P) =
      ∫⁻ p in B.carrier, row B D g p ∂intensity a := by
  exact (lintegral_congr (fun ω => (test_value B (D.N ω) g).symm)).trans
    (Insertion.mecke D B (test_meas B hg))

theorem row_change (hp : preserves B f) (hf : Measurable f)
    (g : Measure Point → ℝ≥0∞) {p : Point} (h : p ∈ B.carrier) :
    row B D (g ∘ act B f) p = row B D g (f p) := by
  apply lintegral_congr
  intro ω
  unfold test
  dsimp only [Function.comp_apply]
  by_cases h1 : first B p (D.N ω + Measure.dirac p)
  · rw [ite_eq_left h1,ite_eq_left ((first_swap B h hp).mpr h1),act_insert B h1 hf]
  · rw [ite_eq_right h1,ite_eq_right (mt (first_swap B h hp).mp h1)]

theorem integral_edit (hp : preserves B f)
    (hf : MeasurePreserving f ((intensity a).restrict B.carrier)
      ((intensity a).restrict B.carrier)) (hg : Measurable g) :
    (∫⁻ ω, g (act B f (D.N ω)) ∂P) = ∫⁻ ω, g (D.N ω) ∂P := by
  let S := {ω | lead B (D.N ω)}
  have hn : Measurable D.N := Measure.measurable_of_measurable_coe _ D.eval
  have ms : MeasurableSet S := hn (lead_meas B)
  have h1 : (∫⁻ ω in S, g (act B f (D.N ω)) ∂P) = ∫⁻ ω in S, g (D.N ω) ∂P := by
    rw [← lintegral_indicator ms,← lintegral_indicator ms]
    change (∫⁻ ω, if lead B (D.N ω) then (g ∘ act B f) (D.N ω) else 0 ∂P) =
      (∫⁻ ω, if lead B (D.N ω) then g (D.N ω) else 0 ∂P)
    rw [leading_mecke B D (hg.comp (act_meas B hf.measurable)),leading_mecke B D hg]
    have e : (∫⁻ p in B.carrier, row B D g (f p) ∂intensity a) =
        ∫⁻ p in B.carrier, row B D g p ∂intensity a := by
      rw [← lintegral_map (row_meas B D hg) hf.measurable,hf.map_eq]
    refine Eq.trans ?_ e
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem B.measurable] with p h
    exact row_change B D hp hf.measurable g h
  have h2 : (∫⁻ ω in Sᶜ, g (act B f (D.N ω)) ∂P) = ∫⁻ ω in Sᶜ, g (D.N ω) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem ms.compl] with ω h
    rw [act_none B (show ¬ lead B (D.N ω) from h)]
  exact (lintegral_add_compl _ ms).symm.trans
    ((congrArg₂ (· + ·) h1 h2).trans (lintegral_add_compl _ ms))

end DotCM.Gate
#check @DotCM.Gate.test_meas
#print axioms DotCM.Gate.test_meas
#check @DotCM.Gate.test_value
#print axioms DotCM.Gate.test_value
#check @DotCM.Gate.row_meas
#print axioms DotCM.Gate.row_meas
#check @DotCM.Gate.leading_mecke
#print axioms DotCM.Gate.leading_mecke
#check @DotCM.Gate.row_change
#print axioms DotCM.Gate.row_change
#check @DotCM.Gate.integral_edit
#print axioms DotCM.Gate.integral_edit
