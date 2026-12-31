import CMTrialProbability
import CMConditionalGain
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Sample the actual unedited field at the unique available atom.
There is no measurable choice assumption. Values off the edit event
are zero for the density and one for the mark coordinate. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable {a : Index} {c : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)

open Unified.Local17.Zoom.Jump (markUnit)
variable {h : ℝ≥0}

def tag (B : Window a) : Kernel Ω Point where
  toFun ω := chosen B (D.N ω)
  measurable' := (chosen_meas B).comp (Measure.measurable_of_measurable_coe _ D.eval)

instance tag_finite (B : Window a) : IsFiniteKernel (tag D B) := by
  refine ⟨1,by finiteness,fun ω => ?_⟩
  change chosen B (D.N ω) univ ≤ 1
  by_cases h : ∃ p, first B p (D.N ω)
  · obtain ⟨p,hp⟩ := h
    simp [chosen_single B hp]
  · simp [chosen_none B h]

def sample (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (f : Ω × Point → ℝ) (d : ℝ) (ω : Ω) :=
  if D.N ω ∈ beforeLow a s hh x hc then
    ∫ p, f (ω,p) ∂tag D (actualBand a s hh x hc) ω
  else d

theorem sample_meas (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    {f : Ω × Point → ℝ} (mf : Measurable f) (d : ℝ) :
    Measurable (sample D s hh x hc f d) := by
  have mn : Measurable D.N := Measure.measurable_of_measurable_coe _ D.eval
  exact Measurable.ite (mn (beforeLow_meas a s hh x hc))
    (mf.stronglyMeasurable.integral_kernel_prod_right'
      (κ:=tag D (actualBand a s hh x hc))).measurable measurable_const

theorem sample_eq (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (f : Ω × Point → ℝ) (d : ℝ) (ω : Ω) {p : Point}
    (hp : first (actualBand a s hh x hc) p (D.N ω)) (hl : rank a c (p.2.2 / markUnit a h) < 1/2) :
    sample D s hh x hc f d ω = f (ω,p) := by
  have e : tag D (actualBand a s hh x hc) ω = Measure.dirac p := chosen_single _ hp
  rw [sample,ite_eq_left ((low_iff s hh x hc hp).mpr hl),e,integral_dirac]

def markAt (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) :=
  sample D s hh x hc (fun u => u.2.2.2 / markUnit a h) 1

theorem markAt_meas (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) :
    Measurable (markAt D s hh x hc) :=
  sample_meas D s hh x hc (by fun_prop) _

theorem sample_valid (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    {f : Ω × Point → ℝ} (hp : ∀ p, 0 ≤ f p) (ω : Ω) :
    let z := markAt D s hh x hc ω
    0 ≤ sample D s hh x hc f 0 ω ∧ z ∈ Icc 1 c ∧ rank a c z < 1/2 := by
  by_cases h0 : D.N ω ∈ beforeLow a s hh x hc
  · obtain ⟨p,he,hl⟩ := h0
    dsimp only [markAt]
    rw [sample_eq D s hh x hc _ _ ω he hl,sample_eq D s hh x hc _ _ ω he hl]
    exact ⟨hp _,he.2.1.2.2,hl⟩
  · simp [sample,markAt,h0,rank_one,hc.le]

theorem source_formula (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (f : Ω × Point → ℝ) (ξ γ : ℝ) (ω : Ω) :
    let y := changedMass a c ξ γ (sample D s hh x hc f 0) (markAt D s hh x hc) ω
    (D.N ω ∉ beforeLow a s hh x hc → y = 0) ∧
    ∀ p, first (actualBand a s hh x hc) p (D.N ω) → rank a c (p.2.2/markUnit a h) < 1/2 →
      let z := p.2.2 / markUnit a h
      y = active ξ γ (f (ω,p)) * (unrank a c (rank a c z + 1/2) - z) := by
  constructor
  · intro he
    simp [changedMass,sample,he,active]
  · intro p he hl
    dsimp only [changedMass,markAt]
    rw [sample_eq D s hh x hc _ _ ω he hl,sample_eq D s hh x hc _ _ ω he hl]

end DotCM.Gate
#check @DotCM.Gate.sample_meas
#print axioms DotCM.Gate.sample_meas
#check @DotCM.Gate.sample_eq
#print axioms DotCM.Gate.sample_eq
#check @DotCM.Gate.markAt_meas
#print axioms DotCM.Gate.markAt_meas
#check @DotCM.Gate.sample_valid
#print axioms DotCM.Gate.sample_valid
#check @DotCM.Gate.source_formula
#print axioms DotCM.Gate.source_formula
