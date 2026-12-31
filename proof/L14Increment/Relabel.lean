import L14Increment.StableMarks

/-! A full PRM in the original admissible filtration for deterministic
rearrangements. The marked space, the underlying sample and the clock of
every jump remain unchanged. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {d p q A B α γ σ : ℝ}

open Stable
variable {s M : ℝ} {a : Stable.Index}

def relabel (a : Index) (s M p z : ℝ) :=
  if z ∈ Icc s M then lower a.val s
    (rearrange (fraction a.val s M) p (fraction a.val s z)) else z

theorem relabel_meas {E : Type*} [MeasurableSpace E] {v z : E → ℝ}
    (a : Index) (s M : ℝ) (hv : Measurable v) (hz : Measurable z) :
    Measurable (fun e => relabel a s M (v e) (z e)) :=
  Measurable.ite (hz measurableSet_Icc) (measurable_const.mul
    ((rearrange_meas (fraction a.val s M) hv ((meas_fraction a.val s).comp hz)).pow_const (-a.val⁻¹))) hz

theorem relabel_on (a : Index) (hs : 0 < s) (sm : s ≤ M) (p : ℝ) :
    let μ := (marks a).restrict (Icc s M)
    MeasurePreserving (relabel a s M p) μ μ := by
  let d := fraction a.val s M
  let ν := ENNReal.ofReal (rate a s) • quantiles d
  have h : MeasurePreserving (fraction a.val s) ((marks a).restrict (Icc s M)) ν :=
    ⟨meas_fraction ..,marks_quantiles a hs sm⟩
  have g : MeasurePreserving (lower a.val s) ν ((marks a).restrict (Icc s M)) :=
    ⟨by unfold lower tail; fun_prop,pareto_marks a hs sm⟩
  have r : MeasurePreserving (rearrange d p) ν ν :=
    (preserve (fraction_pos a.val hs (hs.trans_le sm)).le p).smul_measure _
  refine ⟨relabel_meas _ _ _ measurable_const measurable_id,
    (Measure.map_congr ?_).trans ((g.comp r).comp h).map_eq⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  exact ite_eq_left hz

theorem relabel_full (a : Index) (hs : 0 < s) (sm : s ≤ M) (p : ℝ) :
    MeasurePreserving (relabel a s M p) (marks a) (marks a) := by
  have h := relabel_on a hs sm p
  have e : ((marks a).restrict (Icc s M)ᶜ).map (relabel a s M p) =
      (marks a).restrict (Icc s M)ᶜ := by
    refine (Measure.map_congr (g:=id) ?_).trans Measure.map_id
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with z hz
    exact ite_eq_right hz
  refine ⟨h.measurable,?_⟩
  rw [← Measure.restrict_add_restrict_compl (μ:=marks a) (s:=Icc s M) measurableSet_Icc,
    Measure.map_add _ _ h.measurable,h.map_eq,e]

def move (a : Index) (s M p : ℝ) : Point → Point :=
  Prod.map id (Prod.map id (relabel a s M p))

theorem move_full (a : Index) (hs : 0 < s) (sm : s ≤ M) (p : ℝ) :
    MeasurePreserving (move a s M p) (intensity a) (intensity a) := by
  let t := (volume : Measure ℝ).comap NNReal.toReal
  have : SigmaFinite t := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  exact (MeasurePreserving.id t).prod
    ((MeasurePreserving.id volume).prod (relabel_full a hs sm p))

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {f : Point → Point}

def pullWindow (h : MeasurePreserving f (intensity a) (intensity a)) (U : Window a) :
    Window a :=
  ⟨f ⁻¹' U.carrier,h.measurable U.measurable,by
    rw [h.measure_preimage U.measurable.nullMeasurableSet]
    exact U.finite⟩

def mappedNoise (D : MarkedPRM a P F) (h : MeasurePreserving f (intensity a) (intensity a))
    (time : ∀ x, (f x).1 = x.1) : MarkedPRM a P F where
  N ω := (D.N ω).map f
  eval S hS := by
    simp_rw [Measure.map_apply h.measurable hS]
    exact D.eval _ (h.measurable hS)
  count U := D.count (pullWindow h U)
  measurable U := D.measurable _
  version U := by
    simp_rw [Measure.map_apply h.measurable U.measurable]
    exact D.version (pullWindow h U)
  law U := by
    rw [D.law]
    exact congrArg (fun r : ℝ≥0∞ => poissonMeasure r.toNNReal)
      (h.measure_preimage U.measurable.nullMeasurableSet)
  disjoint n U dis := D.disjoint n (fun i => pullWindow h (U i)) fun i j e =>
    Set.disjoint_left.mpr fun _ u v => Set.disjoint_left.mp (dis e) u v
  past t U hu := D.past t _ fun x hx => (time x).symm.le.trans (hu (f x) hx)
  future t := by
    refine indep_of_indep_of_le (D.future t) le_rfl ?_
    unfold futureCounts
    refine iSup_le fun U => ?_
    exact le_iSup (fun V : {V : Window a // ∀ y ∈ V.carrier, t < y.1} =>
      MeasurableSpace.comap (D.count V.val) inferInstance)
        ⟨pullWindow h U.val,fun x hx => (U.property (f x) hx).trans_eq (time x)⟩

def pairedNoise (D : MarkedPRM a P F) (hs : 0 < s) (sm : s ≤ M) (p : ℝ) :
    MarkedPRM a P F := mappedNoise D (move_full a hs sm p) (fun _ => rfl)

theorem paired_noise_eval (D : MarkedPRM a P F) (hs : 0 < s) (sm : s ≤ M) (p : ℝ)
    (ω : Ω) (C : Set Point) (hc : MeasurableSet C) :
    (pairedNoise D hs sm p).N ω C = D.N ω (move a s M p ⁻¹' C) :=
  Measure.map_apply (move_full a hs sm p).measurable hc

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.relabel_meas
#print axioms SHEUnified.L14Increment.relabel_on
#print axioms SHEUnified.L14Increment.relabel_full
#print axioms SHEUnified.L14Increment.move_full
#print axioms SHEUnified.L14Increment.mappedNoise
#print axioms SHEUnified.L14Increment.pairedNoise
#print axioms SHEUnified.L14Increment.paired_noise_eval
