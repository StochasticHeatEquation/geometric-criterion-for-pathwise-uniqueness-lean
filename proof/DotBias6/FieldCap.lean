import DotBias6.ClockCap
import Unified.Local16.RootMoment

/-! A space-time version for a stopped predictable field. The time domain
is NNReal and the space domain is the whole real line. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {ν : Measure (ℝ≥0 × ℝ)} [SFinite ν] {W : Ω → ℝ≥0 × ℝ → ℝ≥0∞}

def fieldClock (ν : Measure (ℝ≥0 × ℝ)) (W : Ω → ℝ≥0 × ℝ → ℝ≥0∞)
    (t : ℝ≥0) (ω : Ω) := ∫⁻ p in {y | y.1 ≤ t}, W ω p ∂ν

theorem fieldClock_adapted
    (h : Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => W p.1.2 (p.1.1,p.2))) (t : ℝ≥0) :
    Measurable[F t] (fieldClock ν W t) := by
  let : MeasurableSpace Ω := F t
  let c (p : Ω × ℝ≥0 × ℝ) : Iic t := ⟨min p.2.1 t,min_le_right p.2.1 t⟩
  have hc : Measurable c := (measurable_snd.fst.min measurable_const).subtype_mk
  have hm : Measurable (fun p : Ω × ℝ≥0 × ℝ => W p.1 (min p.2.1 t,p.2.2)) := by
    have hu := (measurable_inclusion_predictable (𝓕 := F) (i := t)).comp
      (hc.prodMk measurable_fst)
    exact h.comp (hu.prodMk measurable_snd.snd)
  have hs : MeasurableSet {p : ℝ≥0 × ℝ | p.1 ≤ t} :=
    measurableSet_le measurable_fst measurable_const
  convert hm.lintegral_prod_right' (ν := ν.restrict {p | p.1 ≤ t}) using 1
  ext ω
  apply setLIntegral_congr_fun hs
  intro p hp
  simp [min_eq_left (show p.1 ≤ t from hp)]

theorem predictable_field_cap
    (h : Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => W p.1.2 (p.1.1,p.2)))
    (h0 : ∀ t, ν {p | p.1 = t} = 0) (B : ℝ≥0∞) {Q : Measure Ω}
    (hQ : ∀ᵐ ω ∂Q, (∫⁻ p, W ω p ∂ν) ≤ B) :
    let G := {p : ℝ≥0 × Ω | fieldClock ν W p.1 p.2 ≤ B + 1}
    MeasurableSet[F.predictable] G ∧
    (∀ ω, ∫⁻ p in {p : ℝ≥0 × ℝ | (p.1,ω) ∈ G}, W ω p ∂ν ≤ B + 1) ∧
    ∀ᵐ ω ∂Q, ∀ t, (t,ω) ∈ G := by
  intro G
  let ρ := fun ω => ν.withDensity (W ω)
  have he (ω t) : ρ ω {p | p.1 ≤ t} = fieldClock ν W t ω :=
    withDensity_apply _ (measurableSet_le measurable_fst measurable_const)
  have hz (ω t) : ρ ω {p | p.1 = t} = 0 :=
    withDensity_absolutelyContinuous ν (W ω) (h0 t)
  have hc (t) : Measurable[F t] (fun ω => ρ ω {p | p.1 ≤ t}) := by
    simp_rw [he]
    exact fieldClock_adapted h t
  refine ⟨?_,fun ω => capped_integral measurable_fst h0 (W ω) (B+1),?_⟩
  · have hcap := cap_predictable (time := Prod.fst) hz hc (B+1)
    simp_rw [he] at hcap
    exact hcap
  · filter_upwards [hQ] with ω hw t
    exact (setLIntegral_le_lintegral _ _).trans (hw.trans le_self_add)

#check @predictable_field_cap
#print axioms predictable_field_cap
end DotBias6
