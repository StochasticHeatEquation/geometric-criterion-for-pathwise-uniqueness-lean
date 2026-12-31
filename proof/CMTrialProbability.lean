import CMHalfMark
import CMBandSize
import Mathlib.Probability.ConditionalExpectation

/-! The exact conditional probability of having an editable first mark,
before any solution or coefficient test. It is positive uniformly in h. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable {a : Index} {c : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)

variable {h : ℝ≥0}

def chance (a : Index) (c : ℝ) := (1 - Real.exp (-(massUnit a c / 8)))/2

theorem chance_pos (a : Index) (hc : 1 < c) : 0 < chance a c := by
  have h := mass_pos a hc
  exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) (by norm_num)

def trial (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) (ω : Ω) :=
  (beforeLow a s hh x hc).indicator (fun _ => (1:ℝ)) (D.N ω)

theorem trial_mean (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) :
    (∫ ω, trial D s hh x hc ω ∂P) = chance a c := by
  let B := actualBand a s hh x hc
  let U := physicalEdit a s hh x hc
  let J := (beforeLow a s hh x hc).indicator (fun _ => (1:ℝ))
  let H := {ω | D.count B ω = 0}
  let Z := H.indicator (fun _ => (1:ℝ))
  have hu := physical_law D s hh x hc
  have mn : Measurable D.N := Measure.measurable_of_measurable_coe _ D.eval
  have mj : Measurable J := measurable_const.indicator (beforeLow_meas a s hh x hc)
  have mz : MeasurableSet H := D.measurable B (measurableSet_singleton 0)
  have i1 : Integrable (fun ω => J (D.N ω)) P :=
    (integrable_const _).indicator (mn (beforeLow_meas a s hh x hc))
  have i2 : Integrable (fun ω => J (U (D.N ω))) P :=
    (integrable_const _).indicator (mn (hu.measurable (beforeLow_meas a s hh x hc)))
  have iz : Integrable Z P := (integrable_const _).indicator mz
  have e : (∫ ω, J (U (D.N ω)) ∂P) = ∫ ω, J (D.N ω) ∂P := by
    change (∫ ω, J ((physicalEdit a s hh x hc ∘ D.N) ω) ∂P) = _
    rw [← integral_map (μ:=P) (hu.measurable.comp mn).aemeasurable mj.aestronglyMeasurable,
      ← Measure.map_map hu.measurable mn,hu.map_eq,
      integral_map mn.aemeasurable mj.aestronglyMeasurable]
  have hz : (∫ ω, Z ω ∂P) = Real.exp (-(massUnit a c / 8)) := by
    rw [show Z = H.indicator (fun _ => (1:ℝ)) from rfl,integral_indicator_const _ mz,
      smul_eq_mul,mul_one]
    unfold Measure.real H
    rw [D.void_probability,ENNReal.toReal_ofReal (Real.exp_pos _).le,physical_rate a s hh x hc]
  have eq : (∫ ω, J (D.N ω) + J (U (D.N ω)) + Z ω ∂P) = ∫ _ω, (1:ℝ) ∂P :=
    integral_congr_ae (split_point D s hh x hc)
  have i12 : Integrable (fun ω => J (D.N ω) + J (U (D.N ω))) P := i1.add i2
  rw [integral_add i12 iz,integral_add i1 i2,e,hz,integral_const,probReal_univ,
    one_smul] at eq
  change (∫ ω, J (D.N ω) ∂P) = (1-Real.exp (-(massUnit a c/8)))/2
  linarith

theorem first_restrict {B : Window a} (ν : Measure Point) (p : Point) :
    first B p (ν.restrict B.carrier) ↔ first B p ν := by
  by_cases hp : p ∈ B.carrier
  · unfold first
    rw [Measure.restrict_apply B.measurable,inter_self,Measure.restrict_apply (through_meas B p),
      inter_eq_self_of_subset_left (show through B p ⊆ B.carrier from fun _ h => h.1),
      Measure.restrict_apply (measurableSet_singleton p),inter_eq_self_of_subset_left
        (singleton_subset_iff.mpr hp)]
  · simp [first,hp]

variable [F.IsComplete P]

theorem trial_conditional (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) :
    P[trial D s hh x hc | F s] =ᵐ[P] (fun _ => chance a c) := by
  let B := actualBand a s hh x hc
  obtain ⟨r,h1,h2⟩ := exists_rat_btwn
    (show (s:ℝ) < ((s+h/4:ℝ≥0):ℝ) from NNReal.coe_lt_coe.mpr
      (lt_add_of_pos_right s (by positivity)))
  have h0 : 0 ≤ r := by exact_mod_cast (s.val_nonneg.trans h1.le)
  have hs : s ≤ (r:ℝ).toNNReal := NNReal.coe_le_coe.mp (by
    rw [Real.coe_toNNReal _ (by exact_mod_cast h0 : (0:ℝ) ≤ r)];exact h1.le)
  have sub : B.carrier ⊆ region (.future r) := by
    intro p hp
    have htm : (r:ℝ) < (p.1:ℝ) := h2.trans_le (NNReal.coe_le_coe.mpr hp.1.1)
    have hz : 1 ≤ p.2.2 / Unified.Local17.Zoom.Jump.markUnit a h := hp.2.2.1
    have hd := Unified.Local17.Zoom.Jump.mark_unit_pos a hh
    exact ⟨htm,mem_univ _,hd.trans_le (by simpa using (le_div_iff₀ hd).mp hz)⟩
  have mr := restricted_meas D (c:=.future r) B.measurable
  rw [inter_eq_self_of_subset_left sub] at mr
  have mt : Measurable[evaluations D (.future r)] (trial D s hh x hc) := by
    let J := (beforeLow a s hh x hc).indicator (fun _ => (1:ℝ))
    have mj : Measurable J := measurable_const.indicator (beforeLow_meas a s hh x hc)
    convert mj.comp mr using 1
    funext ω
    change J (D.N ω) = J ((D.N ω).restrict B.carrier)
    simp only [J,indicator,beforeLow,mem_ofPred,B,first_restrict]
  have ind := indep_of_indep_of_le (future_indep D r h0) (F.mono hs) le_rfl
  have eq := condExp_indep_eq (evaluations_le_ambient D (.future r)) (F.le s)
    mt.stronglyMeasurable ind.symm
  rw [trial_mean D s hh x hc] at eq
  exact eq

end DotCM.Gate
#check @DotCM.Gate.chance_pos
#print axioms DotCM.Gate.chance_pos
#check @DotCM.Gate.trial_mean
#print axioms DotCM.Gate.trial_mean
#check @DotCM.Gate.first_restrict
#print axioms DotCM.Gate.first_restrict
#check @DotCM.Gate.trial_conditional
#print axioms DotCM.Gate.trial_conditional
