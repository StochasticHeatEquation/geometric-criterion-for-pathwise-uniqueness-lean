import DS5FiniteCut
import DS5PairCode
import Unified.L15Boundary.MeasuredStart

/-! Integrate the terminal stopped tube on the genuine fresh future input. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart DS5.Success
open scoped NNReal ENNReal ProbabilityTheory Classical
namespace DS5.Cut
set_option maxHeartbeats 1000000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {q H a K A h k b R : ℝ}
  {p : Trial P F q H a K A h} {X : Paths.Process Ω} {θ : Ω → Ω} {δ : Ω → State}
  {E : Type} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
  {f : Reader E} {N : Ω → E} {μ : State} {u : ℝ≥0} {J : ℕ}

theorem fresh_test {r : ℝ≥0} (fresh : Fresh P (F r) N ρ)
    {B : Type*} [MeasurableSpace B] {g : Ω → B} (mg : Measurable[F r] g)
    {l : B × E → ℝ} (ml : Measurable l) (bd : ∀ x, ‖l x‖ ≤ R) :
    Integrable (fun x => l (g x,N x)) P ∧
    P[(fun x => l (g x,N x)) | F r] =ᵐ[P] fun x => ∫ z, l (g x,z) ∂ρ := by
  have m1 := mg.mono (F.le r) le_rfl
  have mi : Measurable (fun x => (g x,N x)) := m1.prodMk fresh.meas
  have mk : Measurable[F r] (fun x => ∫ z, l (g x,z) ∂ρ) :=
    ml.stronglyMeasurable.integral_prod_right'.measurable.comp mg
  have ii : Integrable (fun x => l (g x,N x)) P :=
    (integrable_const R).mono' (ml.comp mi).aestronglyMeasurable (ae_of_all _ fun x => bd _)
  have ik : Integrable (fun x => ∫ z, l (g x,z) ∂ρ) P := by
    apply (integrable_const R).mono' (mk.mono (F.le r) le_rfl).aestronglyMeasurable
    filter_upwards with x
    simpa only [probReal_univ,mul_one,one_mul] using
      norm_integral_le_of_norm_le_const (μ:=ρ) (f:=fun z => l (g x,z)) (ae_of_all _ fun z => bd _)
  refine ⟨ii,(ae_eq_condExp_of_forall_setIntegral_eq (F.le r) ii
    (fun _ _ _ => ik.integrableOn) ?_ mk.aestronglyMeasurable).symm⟩
  intro D hd _
  have j : Integrable l (((P.restrict D).map g).prod ρ) :=
    (integrable_const R).mono' ml.aestronglyMeasurable (ae_of_all _ bd)
  have e := fresh.joint (F.le r) mg hd
  rw [← integral_map (φ:=g) m1.aemeasurable
      ml.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable,
    ← integral_prod _ j,← e,integral_map mi.aemeasurable ml.aestronglyMeasurable]

def partialEvent (J : ℕ) (H R : ℝ) (u : ℝ≥0) := tube diff diff (floorAt J H R) R u

theorem partial_meas (J : ℕ) (H R : ℝ) (u : ℝ≥0) : MeasurableSet (partialEvent J H R u) := by
  let f := floorAt J H R
  have e : partialEvent J H R u =
      ({ω | ∃ t ≤ u, diff t ω < f t} ∪ {ω | ∃ t ≤ u, R < diff t ω})ᶜ := by
    ext ω
    simp only [partialEvent,tube,mem_setOf_eq,mem_compl_iff,mem_union,not_or,not_exists,not_and,not_lt]
    constructor
    · exact fun h => ⟨fun t ht => (h t ht).1,fun t ht => (h t ht).2⟩
    · exact fun h t ht => ⟨h.1 t ht,h.2 t ht⟩
  rw [e]
  refine MeasurableSet.compl (MeasurableSet.union ?_ ?_)
  · exact raw_hit diff (fun t _ => f t)
      (fun t _ => diff_meas t) (fun _ _ => measurable_const) diff_rc
      (fun _ _ => (floor_cont J H R).continuousWithinAt)
  · exact raw_hit (fun _ _ => R) diff (fun _ _ => measurable_const) (fun t _ => diff_meas t)
      (fun _ _ => continuousWithinAt_const) diff_rc


def earned (J : ℕ) (H R : ℝ) (u : ℝ≥0) := (partialEvent J H R u).indicator (diff u)

theorem earned_meas (J : ℕ) (H R : ℝ) (u : ℝ≥0) : Measurable (earned J H R u) :=
  (diff_meas u).indicator (partial_meas J H R u)
theorem earned_bound (hR : 0 < R) (J : ℕ) (H : ℝ) (u : ℝ≥0) (x : Pair) :
    ‖earned J H R u x‖ ≤ R := by
  by_cases e : x ∈ partialEvent J H R u
  · have low : 0 ≤ diff u x :=
      le_trans (by unfold floorAt; have := s_pos J; positivity) (e u le_rfl).1
    rw [earned,indicator_of_mem e,Real.norm_eq_abs,abs_of_nonneg low]
    exact (e u le_rfl).2
  · rw [earned,indicator_of_notMem e,norm_zero]
    exact hR.le

theorem total_mass (x : State) : (x.mass : ℝ) = total x := by
  change (x.toMeasure Set.univ).toNNReal.toReal = (x.toMeasure Set.univ).toReal
  rfl

theorem upper_matches (exit : ExitData p X θ id δ b)
    (o : OrderedRestart P F p.t p.cut μ X θ id N ρ f) :
    ∀ᵐ w ∂P, ∀ v ≤ 2-p.t, upper p v w =
      if w ∈ p.cut then diff v (twoReaders f (starts p.cut X p.t θ id w,N w)) else 0 := by
  have hc := (ae_restrict_iff' (F.le _ _ p.mc)).mp o.paired
  filter_upwards [exit.matching,hc] with w e hw v hv
  rw [upper,Function.comp_apply,before p hv,e v hv]
  by_cases h : w ∈ p.cut
  · rw [if_pos h]
    change _ = ((f (exitAt p.cut X p.t θ w,N w)).val v).mass.toReal -
      ((f (exitAt p.cut X p.t id w,N w)).val v).mass.toReal
    rw [(hw h v).1,(hw h v).2,total_mass,total_mass]
    rfl
  · simp only [if_neg h,gapAt,afterCut_off h,sub_self]

theorem upper_rc (exit : ExitData p X θ id δ b)
    (o : OrderedRestart P F p.t p.cut μ X θ id N ρ f) :
    RC P (upper p) (2-p.t) := by
  filter_upwards [upper_matches exit o] with w hw
  intro t ht
  let g := fun s => if w ∈ p.cut then diff s (twoReaders f (starts p.cut X p.t θ id w,N w)) else 0
  have rc : ContinuousWithinAt g (Ici t) t := by
    by_cases h : w ∈ p.cut
    · simpa only [g,if_pos h] using (diff_rc (twoReaders f (starts p.cut X p.t θ id w,N w)) t)
    · simp only [g,if_neg h]
      exact continuousWithinAt_const
  exact rc.congr_of_eventuallyEq
    ((eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds |>.mono fun s h => hw s h.le)
    (hw t ht.le)

#print axioms fresh_test
#print axioms earned_bound
#print axioms upper_matches
#print axioms upper_rc
end DS5.Cut
