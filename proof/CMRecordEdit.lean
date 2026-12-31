import CMChooseMark

/-! The actual record transformation. At a leading atom in B only that
atom is replaced. For every other input without such an atom it acts
as identity, and its restriction to locally finite records is causal. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Unified.Theory11
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable {a : Index} (B : Window a)

variable {p : Point} {ν : Measure Point} {f g : Point → Point}

def act (f : Point → Point) (ν : Measure Point) : Measure Point :=
  rest B ν + (chosen B ν).map f

theorem act_meas (hf : Measurable f) : Measurable (act B f) :=
  (rest_meas B).add ((Measure.measurable_map f hf).comp (chosen_meas B))

theorem act_none (h : ¬ ∃ p, first B p ν) (f : Point → Point) : act B f ν = ν := by
  have e := split B ν
  rw [chosen_none B h,add_zero] at e
  rw [act,chosen_none B h,Measure.map_zero,add_zero,e]

theorem act_one (hp : first B p ν) (hf : Measurable f) :
    act B f ν = rest B ν + Measure.dirac (f p) := by
  rw [act,chosen_single B hp]
  congr 1
  ext A hA
  rw [Measure.map_apply hf hA,Measure.dirac_apply' _ (hf hA),Measure.dirac_apply' _ hA]
  by_cases h : f p ∈ A
  · rw [indicator_of_mem h,indicator_of_mem (show p ∈ f ⁻¹' A from h)]
    rfl
  · rw [indicator_of_notMem h,indicator_of_notMem (show p ∉ f ⁻¹' A from h)]

theorem act_insert (hp : first B p (ν + Measure.dirac p)) (hf : Measurable f) :
    act B f (ν + Measure.dirac p) = ν + Measure.dirac (f p) := by
  have hz : (Measure.dirac p).restrict {p}ᶜ = 0 := by
    rw [Measure.restrict_eq_zero,Measure.dirac_apply' _ (measurableSet_singleton p).compl]
    simp
  rw [act_one B hp hf,rest,top_single B hp,Measure.restrict_add,hz,add_zero]
  have h0 := (first_insert B hp.2.1).mp hp
  have hs : ν {p} = 0 := measure_mono_null (singleton_subset_iff.mpr
    (show p ∈ through B p from ⟨hp.2.1,le_rfl⟩)) h0.2
  have e := Measure.restrict_add_restrict_compl (μ:=ν) (measurableSet_singleton p)
  rw [Measure.restrict_singleton,hs,zero_smul,zero_add] at e
  rw [e]

def preserves (f : Point → Point) := ∀ p ∈ B.carrier, f p ∈ B.carrier ∧ (f p).1 = p.1

theorem first_swap (hp : p ∈ B.carrier) (hf : preserves B f) :
    first B (f p) (ν + Measure.dirac (f p)) ↔ first B p (ν + Measure.dirac p) := by
  rw [first_insert B (hf p hp).1,first_insert B hp]
  unfold through
  rw [(hf p hp).2]

theorem act_inverse (hf : Measurable f) (hg : Measurable g)
    (hp : preserves B f) (he : ∀ p ∈ B.carrier, g (f p) = p) :
    Function.LeftInverse (act B g) (act B f) := by
  intro ν
  by_cases h : ∃ p, first B p ν
  · obtain ⟨p,hp'⟩ := h
    have h1 : first B p (without ν p + Measure.dirac p) := by
      rw [split_first B hp']; exact hp'
    have h2 := (first_swap B hp'.2.1 hp).mpr h1
    calc
      _ = act B g (act B f (without ν p + Measure.dirac p)) := by rw [split_first B hp']
      _ = _ := by rw [act_insert B h1 hf,act_insert B h2 hg,he p hp'.2.1,split_first B hp']
  · rw [act_none B h,act_none B h]

def lead (ν : Measure Point) : Prop := ∃ p, first B p ν

theorem lead_meas : MeasurableSet {ν | lead B ν} := by
  have eq : {ν | lead B ν} = {ν | chosen B ν univ = 1} := by
    ext ν
    change (∃ p, first B p ν) ↔ _
    constructor
    · rintro ⟨p,hp⟩
      simp [chosen_single B hp]
    · intro h
      by_contra hn
      change chosen B ν univ = 1 at h
      simp [chosen_none B hn] at h
  rw [eq]
  exact measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp
    (chosen_meas B)) measurable_const

end DotCM.Gate
#check @DotCM.Gate.act_meas
#print axioms DotCM.Gate.act_meas
#check @DotCM.Gate.act_none
#print axioms DotCM.Gate.act_none
#check @DotCM.Gate.act_one
#print axioms DotCM.Gate.act_one
#check @DotCM.Gate.act_insert
#print axioms DotCM.Gate.act_insert
#check @DotCM.Gate.first_swap
#print axioms DotCM.Gate.first_swap
#check @DotCM.Gate.act_inverse
#print axioms DotCM.Gate.act_inverse
#check @DotCM.Gate.lead_meas
#print axioms DotCM.Gate.lead_meas
