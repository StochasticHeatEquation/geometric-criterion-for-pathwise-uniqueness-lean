import K3Exhaust

open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology TopologicalSpace
open Unified Unified.Theory12.HAP CriticalGeometry
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.K3.Fixed
open White Cut Zoom Unified.Stable Unified.Theory10 Group13.Band
open Unified.Local19 Theory05.Walsh Theory05.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {f : AbsorptionSign.Test} {r δ : ℝ≥0} {E : Set Ω}

open Unified.Theory06.Vague Physical
def nLaw {a : Index} (D : MarkedPRM a P F) (sf : HasCompactSupport (⇑f))
    (hf : ∀ x, 0 ≤ f x) (r δ : ℝ≥0) (hd : 0 < δ) : Measure Ω :=
  P.withDensity (fun w => ENNReal.ofReal
    (L (shiftedD D r) (remove a 0 δ hd f.continuous sf hf) w))

theorem n_past {a : Index} (D : MarkedPRM a P F) (sf : HasCompactSupport (⇑f))
    (hf : ∀ x, 0 ≤ f x) (r δ : ℝ≥0) (hd : 0 < δ) (me : MeasurableSet[F r] E) :
    IsProbabilityMeasure (nLaw D sf hf r δ hd) ∧ nLaw D sf hf r δ hd E = P E := by
  let V := shiftedD D r
  let B := remove a 0 δ hd f.continuous sf hf
  unfold nLaw
  rw [(commonN_spec D sf hf r δ hd).2.2.2]
  have h : MeasurableSet[(White.later F r) 0] E := by
    rwa [White.later,Unified.Shift.const,add_zero]
  refine ⟨cond_isProbabilityMeasure (absent_pos V B).ne',?_⟩
  by_cases hp : P E = 0
  · rw [hp]
    exact cond_absolutelyContinuous hp
  exact (event_law V B h hp).1

theorem w_past (W : WhiteNoise P F) (sf : HasCompactSupport (⇑f))
    (r δ : ℝ≥0) (me : MeasurableSet[F r] E) :
    IsProbabilityMeasure (Theory05.Walsh.law P (commonW W sf r δ)) ∧
    Theory05.Walsh.law P (commonW W sf r δ) E = P E := by
  obtain ⟨_,_,_,pr,_⟩ := Classical.choose_spec (White.restart W f.continuous sf r δ)
  exact ⟨pr,white_past_mass W sf δ me⟩

theorem same_compl [IsProbabilityMeasure Q] (me : MeasurableSet E) (eq : Q E = P E) :
    Q.real Eᶜ = P.real Eᶜ := by
  rw [measureReal_def,measureReal_def,measure_compl me (measure_ne_top Q _),
    measure_compl me (measure_ne_top P _),measure_univ,measure_univ,eq]

theorem heat_start {ν : FiniteMeasure ℝ} {g : ℝ → ℝ}
    (i : Integrable g) (n : 0 ≤ᵐ[volume] g)
    (eq : (ν : Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (g y))) :
    heatMoment ν 128 = mass128 g := by
  rw [heatMoment,eq,integral_withDensity_eq_integral_toReal_smul₀
    i.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [n] with y hy
  rw [ENNReal.toReal_ofReal hy,smul_eq_mul,mul_comm]

theorem discard_tail [IsProbabilityMeasure Q] {B : Set Ω} {τ : ℝ} (ht : 0 < τ)
    (small : Q.real Eᶜ < τ / 2)
    (b : Q (B ∩ E) ≤ ENNReal.ofReal (τ/2) * Q E) : Q.real B < τ := by
  apply discard small
  have le := b.trans (mul_le_of_le_one_right' (prob_le_one (μ:=Q) (s:=E)))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
#print axioms n_past
#print axioms w_past
#print axioms same_compl
#print axioms heat_start
#print axioms discard_tail
end SHEUnified.K3.Fixed