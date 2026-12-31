import CMMomentRead
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner

/-! Convert the nonnegative conditional estimates to real quantities.
Only the source on the selected normalized interval is used. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal
open SHEUnified.Group11 SHEUnified.Group11.Source
namespace DotCM.Mix
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {q γ : ℝ} {S : Kernel Ω Z} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {H : ℝ≥0 → Ω → ℝ → ℝ}
    {J : ℝ≥0 → Ω → ℝ} {M : ℝ≥0 → Ω → Conv.Space}

variable [IsProbabilityMeasure P]

def outputBound (L D : ℝ≥0∞) :=
  max (L * (1+D)).toReal (heatBudget * (1+D)).toReal

def readings (P : Measure Ω) (G : MeasurableSpace Ω) (A : Set Ω)
    (U V : Ω → ℝ) (c d q : ℝ) : Prop :=
  Integrable U P ∧ Integrable (fun ω => U ω ^ q) P ∧ Integrable V P ∧
    ∀ᵐ ω ∂P, ω ∈ A →
      c ≤ P[U | G] ω ∧ P[fun z => U z ^ q | G] ω ≤ d ∧ P[V | G] ω ≤ d

theorem first_moment {f : Ω → ℝ≥0∞} (hq : 1 ≤ q)
    (hi : (∫⁻ ω, f ω ^ q ∂P) ≠ ∞) :
    (∫⁻ ω, f ω ∂P) ≠ ∞ ∧
      ∀ᵐ ω ∂P, condLExp (F 0) P f ω ≤ 1 + condLExp (F 0) P (fun z => f z ^ q) ω := by
  let Q := fun z => f z ^ q
  have he (ω : Ω) : f ω ≤ 1 + Q ω := Unified.Regular.Chain.one_add_power hq _
  constructor
  · apply ne_top_of_le_ne_top _ (lintegral_mono he)
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hi⟩
  · let g := fun _ : Ω => (1:ℝ≥0∞)
    have hh : condLExp (F 0) P f ≤ᵐ[P] condLExp (F 0) P (g + Q) :=
      condLExp_mono (ae_of_all _ he)
    filter_upwards [hh,condLExp_add_left (mΩ:=F 0) (P:=P) (X:=g) Q aemeasurable_const] with ω hw hk
    have e : condLExp (F 0) P g ω = 1 := congrFun (condLExp_const (F.le 0) P 1) ω
    exact hw.trans_eq (hk.trans (congrArg (fun x => x + condLExp (F 0) P Q ω) e))

theorem real_reading {f : Ω → ℝ≥0∞} {g : Ω → ℝ} (hm : Measurable f)
    (hi : (∫⁻ ω, f ω ∂P) ≠ ∞) (he : (fun ω => (f ω).toReal) =ᵐ[P] g) :
    Integrable g P ∧ (fun ω => (condLExp (F 0) P f ω).toReal) =ᵐ[P] P[g | F 0] :=
  ⟨(integrable_toReal_of_lintegral_ne_top hm.aemeasurable hi).congr he,
    (toReal_condLExp (F 0) hm.aemeasurable hi).trans (condExp_congr_ae he)⟩

set_option maxHeartbeats 2000000 in
theorem read_source {L D : ℝ≥0∞} {c : ℝ} {A : Set Ω} {U V : Ω → ℝ}
    (hq : 1 ≤ q) (hd : D ≠ ∞) (hx : Measurable (X 1))
    (h : sourceDiagnostics P F S X L q)
    (hi : (∫⁻ ω, S ω univ ^ q ∂P) ≠ ∞)
    (ha : ∀ᵐ ω ∂P, ω ∈ A →
      c ≤ (condLExp (F 0) P (fun z => S z univ) ω).toReal ∧
      condLExp (F 0) P (fun z => S z univ ^ q) ω ≤ D)
    (hu : ∀ᵐ ω ∂P, U ω = (X 1 ω).toMeasure.real univ)
    (hv : ∀ᵐ ω ∂P, V ω = (raw4 0 (X 1 ω).toMeasure).toReal) :
    (∀ᵐ ω ∂P, raw4 0 (X 1 ω).toMeasure ≠ ∞) ∧
      readings P (F 0) A U V c (outputBound L D) q := by
  let u₁ := fun ω => (X 1 ω).toMeasure univ
  let v₁ := fun ω => raw4 0 (X 1 ω).toMeasure
  have mm : Measurable (fun ω => (X 1 ω).toMeasure) := measurable_subtypeVal.comp hx
  have mu : Measurable u₁ := (Measure.measurable_coe MeasurableSet.univ).comp mm
  have mv : Measurable v₁ := (raw4_meas 0).comp mm
  obtain ⟨hL,hB,hq',hj',e,h1,h2⟩ := h
  obtain ⟨hs,hs'⟩ := first_moment (F:=F) (f:=fun ω => S ω univ) hq hi
  have hq₁ : (∫⁻ ω, u₁ ω ^ q ∂P) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hL
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hi⟩)) hq'
  have h₁ := (first_moment (F:=F) (f:=u₁) hq hq₁).1
  have h₂ : (∫⁻ ω, v₁ ω ∂P) ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top hB hs) hj'
  have eu : (fun ω => (u₁ ω).toReal) =ᵐ[P] U := hu.mono fun _ hh => hh.symm
  have eq : (fun ω => (u₁ ω ^ q).toReal) =ᵐ[P] fun ω => U ω ^ q := by
    filter_upwards [eu] with ω he
    rw [← ENNReal.toReal_rpow,he]
  obtain ⟨iu,cu⟩ := real_reading (F:=F) mu h₁ eu
  obtain ⟨iq,cq⟩ := real_reading (F:=F) (mu.pow_const q) hq₁ eq
  obtain ⟨iv,cv⟩ := real_reading (F:=F) mv h₂ (g:=V) (hv.mono fun _ hh => hh.symm)
  refine ⟨(ae_lt_top mv h₂).mono fun _ ht => ht.ne,iu,iq,iv,?_⟩
  filter_upwards [ha,hs',e,h1,h2,cu,cq,cv] with ω hw ht he hl hk a b d hA
  obtain ⟨lo,up⟩ := hw hA
  have hf : 1 + D ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hd⟩
  rw [← a,← b,← d]
  refine ⟨lo.trans_eq (congrArg ENNReal.toReal he.symm),?_,?_⟩
  · exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hL hf)
      (hl.trans (mul_le_mul_right (add_le_add le_rfl up) L))).trans (le_max_left _ _)
  · exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hB hf)
      (hk.trans (mul_le_mul_right (ht.trans (add_le_add le_rfl up)) heatBudget))).trans
        (le_max_right _ _)

end DotCM.Mix
#check @DotCM.Mix.first_moment
#print axioms DotCM.Mix.first_moment
#check @DotCM.Mix.real_reading
#print axioms DotCM.Mix.real_reading
#check @DotCM.Mix.read_source
#print axioms DotCM.Mix.read_source
