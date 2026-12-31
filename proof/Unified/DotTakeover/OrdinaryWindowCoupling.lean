import Unified.DotTakeover.OrdinaryWindowGeometry
import Unified.DotTakeover.ClosedWindowPhysical
import ShortRatio

/- Original strong regularized law comparison: same-noise ordered pair,
true heat expectation of the discarded start; no unproved coupling assumption. -/
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory SheTheorem Unified Unified.Local16 CriticalGeometry
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.OrdinaryWindow
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard
open ClosedWindow (chance terminal chance_physical white_any_ambient marked_any_ambient)
open Strong (Fixed)
open G23.JointLaw (Joint WhiteData MarkedData WhiteLaw MarkedLaw)
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob G23.JointLaw.Space.complete G23.JointLaw.Space.rc

section scalar
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f g : Ω → ℝ}

theorem ordered_event_bound {c C : ℝ} (hc : 0 < c) (mf : Measurable f) (mg : Measurable g)
    (if' : Integrable f P) (ig : Integrable g P) (ord : ∀ᵐ w ∂P, f w ≤ g w) :
    P.real {w | g w ∈ Icc c C} ≤ P.real {w | f w ∈ Icc (c/2) C} +
      (2/c)*((∫ w, g w ∂P)-(∫ w, f w ∂P)) := by
  let B := {w | c/2 < g w-f w}
  have mb : MeasurableSet B := measurableSet_lt measurable_const (mg.sub mf)
  have hsub : ∀ᵐ w ∂P, w ∈ {w | g w ∈ Icc c C} → w ∈ {w | f w ∈ Icc (c/2) C} ∪ B := by
    filter_upwards [ord] with w hw hg
    by_cases hb : w ∈ B
    · exact Or.inr hb
    exact Or.inl ⟨by
      have hh : g w-f w ≤ c/2 := le_of_not_gt hb
      linarith [hg.1],hw.trans hg.2⟩
  have h0 : P.real {w | g w ∈ Icc c C} ≤ P.real {w | f w ∈ Icc (c/2) C} + P.real B := by
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans (measureReal_union_le _ _)
  have iB : Integrable (B.indicator (fun _ => c/2)) P := (integrable_const _).indicator mb
  have hB : (c/2)*P.real B ≤ ∫ w, g w-f w ∂P := by
    have h := integral_mono_ae iB (ig.sub if') (by
      filter_upwards [ord] with w hw
      by_cases hb : w ∈ B
      · rw [indicator_of_mem hb]; exact (show c/2 < g w-f w from hb).le
      · rw [indicator_of_notMem hb]; exact sub_nonneg.mpr hw)
    rw [integral_indicator mb,setIntegral_const,smul_eq_mul,mul_comm] at h
    exact h
  have mark : P.real B ≤ (2/c)*((∫ w, g w ∂P)-(∫ w, f w ∂P)) := by
    rw [integral_sub ig if'] at hB
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hc).mpr
    calc P.real B*c = 2*((c/2)*P.real B) := by ring
         _ ≤ 2*((∫ w, g w ∂P)-(∫ w, f w ∂P)) := mul_le_mul_of_nonneg_left hB (by norm_num)
  exact h0.trans (add_le_add le_rfl mark)
end scalar

/-- A single original equation path supplies the heat mean at any positive lag. -/
theorem physical_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 inferInstance} [F.IsComplete P] [F.IsRightContinuous]
    {a γ : ℝ} {d : ClockRoot.Driver P F a} {b : SHEClosed.Conditional.Scheme a}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FM}
    (sol : SchemePath d b γ μ X u) (v : ℝ≥0) {s : ℝ} (hs : 0 < s) (k x : ℝ) :
    Integrable (fun w => s^(-k)*HeatStart.evolve (X v w) s x) P ∧
    (∫ w, s^(-k)*HeatStart.evolve (X v w) s x ∂P) = s^(-k)*HeatStart.evolve μ ((v:ℝ)+s) x := by
  have hi := (Strong.path_equation sol).2.1.initial
  have hm := (regularized_bounds sol (B:=μ.mass) le_rfl).1.heat.projection
  obtain ⟨j,hj⟩ := deterministicRead hi hm v hs x
  exact ⟨j.const_mul _,by rw [integral_const_mul,hj]⟩

theorem white_ordered_window (b : Fixed 2) {γ : ℝ} (hγ : RootAux.Admissible 2 γ)
    {Q : FM → ProbabilityMeasure (Joint WhiteData)}
    (huQ : ∀ μ R, WhiteLaw.{0} b.regular γ μ R → R = Q μ)
    (μ ν : FM) (hle : μ.toMeasure ≤ ν.toMeasure) (v : ℝ≥0) {s c C : ℝ} (hs : 0 < s) (hc : 0 < c)
    (k x : ℝ) :
    (chance s k x (Icc c C) (terminal v (Q ν))).toReal ≤
      (chance s k x (Icc (c/2) C) (terminal v (Q μ))).toReal +
        (2/c)*s^(-k)*(HeatStart.evolve ν ((v:ℝ)+s) x-HeatStart.evolve μ ((v:ℝ)+s) x) := by
  let M : Bool → FM := fun i => if i then ν else μ
  obtain ⟨S,_,W,X,u,hx,ho⟩ := Strong.white_common M b hγ
  let f := fun w => s^(-k)*HeatStart.evolve (X false v w) s x
  let g := fun w => s^(-k)*HeatStart.evolve (X true v w) s x
  have mf : Measurable f := ((ClosedWindow.heat_fixed_center s x hs).measurable.comp
    (((hx false).data.adapted v).mono (S.ℱ.le v) le_rfl)).const_mul _
  have mg : Measurable g := ((ClosedWindow.heat_fixed_center s x hs).measurable.comp
    (((hx true).data.adapted v).mono (S.ℱ.le v) le_rfl)).const_mul _
  obtain ⟨if',ef⟩ := physical_mean (d:=.white W) (hx false) v hs k x
  obtain ⟨ig,eg⟩ := physical_mean (d:=.white W) (hx true) v hs k x
  have ord : ∀ᵐ w ∂S.P, f w ≤ g w := ho.mono fun w hw =>
    mul_le_mul_of_nonneg_left (HeatStart.mono (X false v w) (hw false true hle v) hs x) (by positivity)
  have hh := ordered_event_bound (C:=C) hc mf mg if' ig ord
  have hf : chance s k x (Icc (c/2) C) (terminal v (Q μ)) = S.P {w | f w ∈ Icc (c/2) C} := by
    change chance s k x (Icc (c/2) C) (terminal v (Q (M false))) = _
    rw [white_any_ambient hγ huQ (hx false) v, chance_physical hs isClosed_Icc (hx false).data.adapted]
  have hg : chance s k x (Icc c C) (terminal v (Q ν)) = S.P {w | g w ∈ Icc c C} := by
    change chance s k x (Icc c C) (terminal v (Q (M true))) = _
    rw [white_any_ambient hγ huQ (hx true) v, chance_physical hs isClosed_Icc (hx true).data.adapted]
  rw [hf,hg,← measureReal_def,← measureReal_def]
  change (∫ w, f w ∂S.P) = _ at ef
  change (∫ w, g w ∂S.P) = _ at eg
  rw [ef,eg] at hh
  exact hh.trans_eq (by simp only [M,Bool.false_eq_true,if_false,if_true]; ring)

theorem marked_ordered_window (δ : Stable.Index) (b : Fixed δ.val) {γ : ℝ} (hγ : RootAux.Admissible δ.val γ)
    {Q : FM → ProbabilityMeasure (Joint MarkedData)}
    (huQ : ∀ μ R, MarkedLaw.{0} (α:=δ) b.regular γ μ R → R = Q μ)
    (μ ν : FM) (hle : μ.toMeasure ≤ ν.toMeasure) (v : ℝ≥0) {s c C : ℝ} (hs : 0 < s) (hc : 0 < c)
    (k x : ℝ) :
    (chance s k x (Icc c C) (terminal v (Q ν))).toReal ≤
      (chance s k x (Icc (c/2) C) (terminal v (Q μ))).toReal +
        (2/c)*s^(-k)*(HeatStart.evolve ν ((v:ℝ)+s) x-HeatStart.evolve μ ((v:ℝ)+s) x) := by
  let M : Bool → FM := fun i => if i then ν else μ
  obtain ⟨S,_,D,X,u,hx,ho⟩ := Strong.marked_common M δ b hγ
  let f := fun w => s^(-k)*HeatStart.evolve (X false v w) s x
  let g := fun w => s^(-k)*HeatStart.evolve (X true v w) s x
  have mf : Measurable f := ((ClosedWindow.heat_fixed_center s x hs).measurable.comp
    (((hx false).data.adapted v).mono (S.ℱ.le v) le_rfl)).const_mul _
  have mg : Measurable g := ((ClosedWindow.heat_fixed_center s x hs).measurable.comp
    (((hx true).data.adapted v).mono (S.ℱ.le v) le_rfl)).const_mul _
  obtain ⟨if',ef⟩ := physical_mean (d:=.marked D) (hx false) v hs k x
  obtain ⟨ig,eg⟩ := physical_mean (d:=.marked D) (hx true) v hs k x
  have ord : ∀ᵐ w ∂S.P, f w ≤ g w := ho.mono fun w hw =>
    mul_le_mul_of_nonneg_left (HeatStart.mono (X false v w) (hw false true hle v) hs x) (by positivity)
  have hh := ordered_event_bound (C:=C) hc mf mg if' ig ord
  have hf : chance s k x (Icc (c/2) C) (terminal v (Q μ)) = S.P {w | f w ∈ Icc (c/2) C} := by
    change chance s k x (Icc (c/2) C) (terminal v (Q (M false))) = _
    rw [marked_any_ambient hγ huQ (hx false) v, chance_physical hs isClosed_Icc (hx false).data.adapted]
  have hg : chance s k x (Icc c C) (terminal v (Q ν)) = S.P {w | g w ∈ Icc c C} := by
    change chance s k x (Icc c C) (terminal v (Q (M true))) = _
    rw [marked_any_ambient hγ huQ (hx true) v, chance_physical hs isClosed_Icc (hx true).data.adapted]
  rw [hf,hg,← measureReal_def,← measureReal_def]
  change (∫ w, f w ∂S.P) = _ at ef
  change (∫ w, g w ∂S.P) = _ at eg
  rw [ef,eg] at hh
  exact hh.trans_eq (by simp only [M,Bool.false_eq_true,if_false,if_true]; ring)

end Unified.DotTakeover.OrdinaryWindow
#print axioms Unified.DotTakeover.OrdinaryWindow.ordered_event_bound
#print axioms Unified.DotTakeover.OrdinaryWindow.physical_mean
#print axioms Unified.DotTakeover.OrdinaryWindow.white_ordered_window
#print axioms Unified.DotTakeover.OrdinaryWindow.marked_ordered_window
