import L14Increment.Relabel

/-! A predictable transformation of the original Poisson noise. We
allow arbitrary random dependence on the predictable past. The map
may differ from the identity inside one finite-intensity window. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}

structure Shuffle (a : Stable.Index) {Ω : Type*} [m : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 m) where
  f : Ω → Point → Point
  time : ∀ ω z, (f ω z).1 = z.1
  law : ∀ ω, MeasurePreserving (f ω) (intensity a) (intensity a)
  pred : ∀ g : Point → ℝ, Measurable g → MarkedPredictable F (fun z => g (f z.1 z.2))
  outside : ∃ W : Window a, ∀ ω z, z ∉ W.carrier → f ω z = z

namespace Shuffle
variable (S : Shuffle a F) (D : MarkedPRM a P F)

def measure (ω : Ω) : Measure Point := (D.N ω).map (S.f ω)

theorem eval (ω : Ω) {C : Set Point} (h : MeasurableSet C) :
    S.measure D ω C = D.N ω (S.f ω ⁻¹' C) := Measure.map_apply (S.law ω).measurable h

theorem finite (C : Window a) : ∀ᵐ ω ∂P, S.measure D ω C.carrier ≠ ∞ := by
  obtain ⟨W,hW⟩ := S.outside
  filter_upwards [D.version C,D.version W] with ω hc hw
  rw [S.eval D ω C.measurable]
  refine ne_top_of_le_ne_top ?_ ((measure_mono ?_).trans
    (measure_union_le (μ := D.N ω) C.carrier W.carrier))
  · rw [hc,hw]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _,ENNReal.natCast_ne_top _⟩
  intro z hz
  by_cases e : z ∈ W.carrier
  · exact Or.inr e
  exact Or.inl (by simpa only [mem_preimage,hW ω z e] using hz)

theorem simple {g : Point → ℝ} (m : Measurable g) {b : ℝ} (hb : ∀ z, ‖g z‖ ≤ b)
    (C : Window a) (hc : ∀ z, z ∉ C.carrier → g z = 0) :
    SimpleWindow a F (fun z => g (S.f z.1 z.2)) := by
  obtain ⟨W,hW⟩ := S.outside
  refine ⟨S.pred g m,⟨b,fun _ => hb _⟩,
    ⟨⟨C.carrier ∪ W.carrier,C.measurable.union W.measurable,ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨C.finite,W.finite⟩) (measure_union_le _ _)⟩,?_⟩⟩
  intro z hz
  rw [hW z.1 z.2 (fun h => hz (Or.inr h))]
  exact hc _ (fun h => hz (Or.inl h))

theorem raw_value {g : Point → ℝ} (mg : Measurable g) (t : ℝ≥0) (ω : Ω) :
    D.value (fun z => g (S.f z.1 z.2)) t ω =
    raw a (S.measure D ω) g t := by
  have h : S.f ω ⁻¹' {z : Point | z.1 ≤ t} = {z : Point | z.1 ≤ t} := by
    ext z; simp [S.time]
  have e (μ : Measure Point) :
      (∫ z in {z : Point | z.1 ≤ t}, g z ∂μ.map (S.f ω)) =
      ∫ z in {z : Point | z.1 ≤ t}, g (S.f ω z) ∂μ := by
    rw [Measure.restrict_map (S.law ω).measurable (measurableSet_le measurable_fst measurable_const),
      h,integral_map (S.law ω).measurable.aemeasurable mg.aestronglyMeasurable]
  have i := e (intensity a)
  rw [(S.law ω).map_eq] at i
  rw [MarkedPRM.value,raw,raw,measure,e,i]

theorem past [F.IsComplete P] (C : Window a) (t : ℝ≥0) (ht : ∀ z ∈ C.carrier, z.1 ≤ t) :
    Measurable[F t] (fun ω => S.measure D ω C.carrier) := by
  let g : Point → ℝ := C.carrier.indicator 1
  have mg : Measurable g := measurable_const.indicator C.measurable
  have hg : ∀ z, ‖g z‖ ≤ 1 := by
    intro z
    by_cases hz : z ∈ C.carrier <;> simp [g,hz]
  have hr := S.simple mg hg C (fun _ h => indicator_of_notMem h _)
  have eq (N : Measure Point) :
      raw a N g t = (N C.carrier).toReal - (intensity a C.carrier).toReal := by
    have e : C.carrier ∩ {z : Point | z.1 ≤ t} = C.carrier :=
      inter_eq_self_of_subset_left (fun z hz => ht z hz)
    rw [raw,show g = C.carrier.indicator (1 : Point → ℝ) from rfl,integral_indicator_one C.measurable,
      integral_indicator_one C.measurable,measureReal_def,measureReal_def,
      Measure.restrict_apply C.measurable,Measure.restrict_apply C.measurable,e]
  have hm := ((D.value_adapted hr t).add_const (intensity a C.carrier).toReal).ennreal_ofReal
  intro B hB
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) (hm hB)
  filter_upwards [S.finite D C] with ω hw
  simp only [mem_preimage,S.raw_value D mg,eq,sub_add_cancel,ENNReal.ofReal_toReal hw]

theorem measurable [F.IsComplete P] {C : Set Point} (hc : MeasurableSet C) :
    Measurable (fun ω => S.measure D ω C) := by
  let A (n : ℕ) := C ∩ spanningSets (intensity a) n ∩ {p : Point | p.1 ≤ n}
  have hm (n : ℕ) : MeasurableSet (A n) :=
    (hc.inter (measurableSet_spanningSets _ _)).inter
      (measurableSet_le measurable_fst measurable_const)
  have he : Monotone A := by
    intro i j ij z hz
    exact ⟨⟨hz.1.1,spanningSets_mono ij hz.1.2⟩, (show z.1 ≤ (i:ℝ≥0) from hz.2).trans (Nat.cast_le.mpr ij)⟩
  have e : (⋃ n, A n) = C := by
    ext z
    constructor
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact hn.1.1
    intro hz
    obtain ⟨n,hn⟩ := mem_iUnion.mp (show z ∈ ⋃ n, spanningSets (intensity a) n by simp)
    obtain ⟨k,hk⟩ := exists_nat_ge z.1
    exact mem_iUnion.mpr ⟨max n k,⟨hz,spanningSets_mono (le_max_left _ _) hn⟩,
      hk.trans (Nat.cast_le.mpr (le_max_right _ _))⟩
  have ma (n : ℕ) : Measurable (fun ω => S.measure D ω (A n)) :=
    (S.past D ⟨A n,hm n,ne_top_of_le_ne_top (measure_spanningSets_lt_top _ n).ne
      (measure_mono (fun _ h => h.1.2))⟩ n (fun _ h => h.2)).mono (F.le _) le_rfl
  rw [← e]
  simpa only [he.measure_iUnion] using Measurable.iSup ma

end Shuffle

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Shuffle.finite
#print axioms SHEUnified.L14Increment.Shuffle.raw_value
#print axioms SHEUnified.L14Increment.Shuffle.past
#print axioms SHEUnified.L14Increment.Shuffle.measurable
