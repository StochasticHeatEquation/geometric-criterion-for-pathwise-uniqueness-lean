import Actual.WindowLaw
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Law
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open PathSpace Driven Tight ProbabilityTheory
open scoped CompactlySupported
variable {t : ℝ≥0} {b : Scheme a}
attribute [local instance] Slice.measure_borel Slice.measure_countable
variable {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} {G : Filtration ℝ≥0 l}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (D : MarkedPRM δ P F) (B : MarkedPRM δ Q G)
    {ι : Type} [Fintype ι] [DecidableEq ι]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem through {X : Type*} [mX : MeasurableSpace X] {E : Type*} [mE : MeasurableSpace E]
    {f : Ω → X} {g : Λ → X} {j : X → E} (hf : Measurable f) (hg : Measurable g)
    (hj : Measurable j) (hi : mX ≤ mE.comap j)
    (h : P.map (j ∘ f) = Q.map (j ∘ g)) : P.map f = Q.map g := by
  ext s hs
  obtain ⟨U,hU,rfl⟩ := hi s hs
  rw [← Measure.map_apply hj hU,← Measure.map_apply hj hU,Measure.map_map hj hf,
    Measure.map_map hj hg,h]

def windows (δ : Index) (N : Measure Point) (A : Window δ) := N A.carrier

theorem windows_meas (δ : Index) : Measurable (windows δ) :=
  Measurable.of_eval fun A => Measure.measurable_coe A.measurable

/-- Finite-intensity windows generate the full evaluation σ-field, even
on point measures that are not finite on the entire space. -/
theorem windows_generate (δ : Index) :
    (inferInstance : MeasurableSpace (Measure Point)) ≤ MeasurableSpace.comap (windows δ) inferInstance := by
  let g : MeasurableSpace (Measure Point) := MeasurableSpace.comap (windows δ) inferInstance
  have he : Measurable[g] (windows δ) := Measurable.of_comap_le le_rfl
  suffices h : @Measurable (Measure Point) (Measure Point) g Measure.instMeasurableSpace id from
    fun _ hs => h hs
  apply Measure.measurable_measure.mpr
  intro s hs
  let A : ℕ → Window δ := fun n => ⟨s ∩ spanningSets (intensity δ) n,
    hs.inter (measurableSet_spanningSets _ _),ne_top_of_le_ne_top
      (measure_spanningSets_lt_top _ _).ne (measure_mono inter_subset_right)⟩
  have hm : Monotone (fun n => (A n).carrier) :=
    fun _ _ h => inter_subset_inter_right _ (monotone_spanningSets _ h)
  have ha : (⋃ n, (A n).carrier) = s := by
    simp only [A,← inter_iUnion,iUnion_spanningSets,inter_univ]
  have H (ν : Measure Point) : id ν s = ⨆ n, windows δ ν (A n) := by
    exact (congrArg ν ha.symm).trans hm.measure_iUnion
  simp_rw [H]
  exact Measurable.iSup fun n => (measurable_pi_apply (A n)).comp he

theorem point_law : P.map D.N = Q.map B.N := by
  classical
  have hd := Measure.measurable_measure.mpr D.eval
  have hb := Measure.measurable_measure.mpr B.eval
  apply through hd hb (windows_meas δ) (windows_generate δ)
  let R := P.map (windows δ ∘ D.N)
  let K := fun (s : Finset (Window δ)) => R.map (s.restrict (π:=fun _ => ℝ≥0∞))
  refine IsProjectiveLimit.unique (P:=K) (fun _ => rfl) ?_
  intro s
  unfold K R
  rw [Measure.map_map (Finset.measurable_restrict _) ((windows_meas δ).comp hb),
    Measure.map_map (Finset.measurable_restrict _) ((windows_meas δ).comp hd)]
  exact finite_windows B D (fun i : s => i.val)

end SHEClosed.Actual.Law
