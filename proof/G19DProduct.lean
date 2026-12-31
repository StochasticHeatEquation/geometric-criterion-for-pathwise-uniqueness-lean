import G19DFuture
import Actual.PullWhite
import Actual.PullStable
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ}
    [IsProbabilityMeasure Q] {J : Filtration ℝ≥0 l} {p : Λ → Ω}
    {a : Stable.Index} {γ : ℝ} {μ : FiniteMeasure ℝ}
    {U : Paths.Process Ω} {u : Paths.Field Ω}

def rectangles (R S : MeasurableSpace Ω) : Set (Set (Ω × Ω)) :=
  {E | ∃ A B, MeasurableSet[R] A ∧ MeasurableSet[S] B ∧ A ×ˢ B = E}

theorem rectangle_system (R S : MeasurableSpace Ω) : IsPiSystem (rectangles R S) := by
  rintro _ ⟨A,B,ha,hb,rfl⟩ _ ⟨C,D,hc,hd,rfl⟩ _
  exact ⟨A ∩ C,B ∩ D,ha.inter hc,hb.inter hd,prod_inter_prod.symm⟩

theorem rectangle_sigma (R S : MeasurableSpace Ω) :
    R.comap (Prod.fst : Ω × Ω → Ω) ⊔ S.comap Prod.snd ≤
      MeasurableSpace.generateFrom (rectangles R S) := by
  refine sup_le ?_ ?_
  · rintro _ ⟨A,hA,rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      (show _ ∈ rectangles R S from ⟨A,univ,hA,MeasurableSet.univ,prod_univ⟩)
  rintro _ ⟨B,hB,rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom
    (show _ ∈ rectangles R S from ⟨univ,B,MeasurableSet.univ,hB,univ_prod⟩)

theorem copied_future {R S : MeasurableSpace Ω} (hr : R ≤ m) (hs : S ≤ m)
    (hi : Indep R S P) :
    Indep (R.comap Prod.fst ⊔ R.comap Prod.snd)
      (S.comap Prod.fst ⊔ S.comap Prod.snd) (letI : MeasurableSpace Ω := m; P.prod P) := by
  letI : MeasurableSpace Ω := m
  have hb {A : MeasurableSpace Ω} (ha : A ≤ m) :
      ∀ E ∈ rectangles A A, MeasurableSet[m.prod m] E := by
    rintro _ ⟨U,V,hu,hv,rfl⟩
    exact (ha U hu).prod (ha V hv)
  have hd : IndepSets (rectangles R R) (rectangles S S) (P.prod P) := by
    rw [IndepSets_iff]
    rw [Indep_iff] at hi
    rintro _ _ ⟨U,V,hu,hv,rfl⟩ ⟨A,B,ha,hb',rfl⟩
    rw [prod_inter_prod,Measure.prod_prod,Measure.prod_prod,Measure.prod_prod,
      hi U A hu ha,hi V B hv hb']
    exact mul_mul_mul_comm _ _ _ _
  exact indep_of_indep_of_le (IndepSets.indep' (hb (A:=R) hr) (hb (A:=S) hs)
    (rectangle_system _ _) (rectangle_system _ _) hd) (rectangle_sigma _ _) (rectangle_sigma _ _)

abbrev Twice (P : Measure Ω) := NullMeasurableSpace (Ω × Ω) (P.prod P)
abbrev twice (P : Measure Ω) := (P.prod P).completion
instance twice_probability (P : Measure Ω) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (twice P) := ⟨measure_univ (μ := P.prod P)⟩

def first (P : Measure Ω) (z : Twice P) := z.1
def second (P : Measure Ω) (z : Twice P) := z.2

theorem first_law (P : Measure Ω) [IsProbabilityMeasure P] :
    MeasurePreserving (first P) (twice P) P := by
  have h : Measurable (first P) := (measurable_fst.nullMeasurable (μ := P.prod P)).measurable'
  refine ⟨h,?_⟩
  ext s hs
  rw [Measure.map_apply h hs]
  change (P.prod P) (Prod.fst ⁻¹' s) = _
  rw [← prod_univ,Measure.prod_prod,measure_univ,mul_one]

theorem second_law (P : Measure Ω) [IsProbabilityMeasure P] :
    MeasurePreserving (second P) (twice P) P := by
  have h : Measurable (second P) := (measurable_snd.nullMeasurable (μ := P.prod P)).measurable'
  refine ⟨h,?_⟩
  ext s hs
  rw [Measure.map_apply h hs]
  change (P.prod P) (Prod.snd ⁻¹' s) = _
  rw [← univ_prod,Measure.prod_prod,measure_univ,one_mul]

theorem two_independent {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : Ω → X} {g : Ω → Y} (P : Measure Ω) [IsProbabilityMeasure P]
    (hf : Measurable f) (hg : Measurable g) :
    IndepFun (f ∘ first P) (g ∘ second P) (twice P) := by
  have h := indepFun_prod (μ := P) (ν := P) hf hg
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  exact h

def base (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Twice P)) where
  seq t := (F t).comap (first P) ⊔ (F t).comap (second P)
  mono' _ _ h := sup_le_sup (MeasurableSpace.comap_mono (F.mono h))
    (MeasurableSpace.comap_mono (F.mono h))
  le' t := sup_le ((MeasurableSpace.comap_mono (F.le t)).trans (first_law P).measurable.comap_le)
    ((MeasurableSpace.comap_mono (F.le t)).trans (second_law P).measurable.comap_le)

abbrev productF (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) :=
  usual (twice P) (base P F)

theorem first_retains (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) :
    Retains P F (twice P) (productF P F) (first P) :=
  ⟨first_law P,fun t => le_trans le_sup_left (le_usual (P := twice P) (base P F) t)⟩

theorem second_retains (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) :
    Retains P F (twice P) (productF P F) (second P) :=
  ⟨second_law P,fun t => le_trans le_sup_right (le_usual (P := twice P) (base P F) t)⟩

theorem together {H : ℝ≥0 → MeasurableSpace Ω} (h : OpenFuture P H)
    (hi : ∀ t, Indep (F t) (H t) P) (t : ℝ≥0) :
    Indep (productF P F t) ((H t).comap (first P) ⊔ (H t).comap (second P)) (twice P) := by
  refine ((h.lift (first_law P)).join (h.lift (second_law P))).right (F := base P F) ?_ t
  intro s
  have he := copied_future (F.le s) (h.small s) (hi s)
  rw [Indep_iff] at he ⊢
  exact he

def whitePair (W V : WhiteNoise P F) : Prop :=
  IndepFun (fun w A => W.value A w) (fun w A => V.value A w) P ∧
  ∀ s, Indep (F s) (futureNoise W.value s ⊔ futureNoise V.value s) P

def markedPair (D E : MarkedPRM a P F) : Prop :=
  IndepFun D.N E.N P ∧
  IndepFun (fun w A => D.count A w) (fun w A => E.count A w) P ∧
  ∀ s, Indep (F s) (futureCounts D.count s ⊔ futureCounts E.count s) P

theorem noise_comap (W : WhiteNoise P F) (p : Λ → Ω) (s : ℝ≥0) :
    futureNoise (fun A => W.value A ∘ p) s = (futureNoise W.value s).comap p := by
  unfold futureNoise
  rw [MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp]

theorem measure_read (D : MarkedPRM a P F) : Measurable D.N := by
  apply Measure.measurable_of_measurable_coe
  exact D.eval

theorem white_copy (W : WhiteNoise P F) :
    ∃ W' V : WhiteNoise (twice P) (productF P F),
      (∀ A, W'.value A = W.value A ∘ first P) ∧ (∀ A, V.value A = W.value A ∘ second P) ∧
      whitePair W' V := by
  have h := together (future_white W) W.future
  let W' := projectWhite W (first_law P) (first_retains P F).past
    (fun s => indep_of_indep_of_le_right (h s) le_sup_left)
  let V := projectWhite W (second_law P) (second_retains P F).past
    (fun s => indep_of_indep_of_le_right (h s) le_sup_right)
  have hm : Measurable (fun w A => W.value A w) := Measurable.of_eval W.measurable
  refine ⟨W',V,fun _ => rfl,fun _ => rfl,two_independent P hm hm,?_⟩
  intro s
  change Indep _ (futureNoise (fun A => W.value A ∘ first P) s ⊔
    futureNoise (fun A => W.value A ∘ second P) s) _
  rw [noise_comap,noise_comap]
  exact h s

theorem marked_copy (D : MarkedPRM a P F) :
    ∃ D' E : MarkedPRM a (twice P) (productF P F),
      D'.N = D.N ∘ first P ∧ E.N = D.N ∘ second P ∧
      (∀ A, D'.count A = D.count A ∘ first P) ∧
      (∀ A, E.count A = D.count A ∘ second P) ∧ markedPair D' E := by
  have h := together (future_marked D) D.future
  let D' := pull_driver D (first_law P) (first_retains P F).past (by
    intro s
    rw [counts_comap]
    exact indep_of_indep_of_le_right (h s) le_sup_left)
  let E := pull_driver D (second_law P) (second_retains P F).past (by
    intro s
    rw [counts_comap]
    exact indep_of_indep_of_le_right (h s) le_sup_right)
  have hm : Measurable (fun w A => D.count A w) := Measurable.of_eval D.measurable
  refine ⟨D',E,rfl,rfl,fun _ => rfl,fun _ => rfl,two_independent P (measure_read D) (measure_read D),
    two_independent P hm hm,?_⟩
  intro s
  change Indep _ (futureCounts (fun A => D.count A ∘ first P) s ⊔
    futureCounts (fun A => D.count A ∘ second P) s) _
  rw [counts_comap,counts_comap]
  exact h s

variable [F.IsComplete P] [F.IsRightContinuous]
theorem retained_white {W : WhiteNoise P F} {V : WhiteNoise Q J}
    [J.IsComplete Q] [J.IsRightContinuous] (r : Retains P F Q J p)
    (he : ∀ A, V.value A = W.value A ∘ p) (hu : Gaussian.WeakSolution W γ μ U u) :
    Gaussian.WeakSolution V γ μ (process p U) (Inclusion.field p u) :=
  ⟨hu.admissible,r.weak hu.paths,fun _ hf => r.whiteIdentity he hu.paths.predictable
    (hu.equation _ hf)⟩

theorem retained_marked {D : MarkedPRM a P F} {E : MarkedPRM a Q J}
    [J.IsComplete Q] [J.IsRightContinuous] (r : Retains P F Q J p)
    (he : E.N = D.N ∘ p) (hu : Stable.LocalWeakSolution D γ μ U u) :
    Stable.LocalWeakSolution E γ μ (process p U) (Inclusion.field p u) :=
  ⟨hu.admissible,r.weak hu.paths,fun _ hf => r.localIdentity he (hu.equation _ hf)⟩

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.rectangles
#print axioms SHEUnified.Group19.Triangle.rectangles
#check @SHEUnified.Group19.Triangle.rectangle_system
#print axioms SHEUnified.Group19.Triangle.rectangle_system
#check @SHEUnified.Group19.Triangle.rectangle_sigma
#print axioms SHEUnified.Group19.Triangle.rectangle_sigma
#check @SHEUnified.Group19.Triangle.copied_future
#print axioms SHEUnified.Group19.Triangle.copied_future
#check @SHEUnified.Group19.Triangle.Twice
#print axioms SHEUnified.Group19.Triangle.Twice
#check @SHEUnified.Group19.Triangle.twice
#print axioms SHEUnified.Group19.Triangle.twice
#check @SHEUnified.Group19.Triangle.first
#print axioms SHEUnified.Group19.Triangle.first
#check @SHEUnified.Group19.Triangle.second
#print axioms SHEUnified.Group19.Triangle.second
#check @SHEUnified.Group19.Triangle.first_law
#print axioms SHEUnified.Group19.Triangle.first_law
#check @SHEUnified.Group19.Triangle.second_law
#print axioms SHEUnified.Group19.Triangle.second_law
#check @SHEUnified.Group19.Triangle.two_independent
#print axioms SHEUnified.Group19.Triangle.two_independent
#check @SHEUnified.Group19.Triangle.base
#print axioms SHEUnified.Group19.Triangle.base
#check @SHEUnified.Group19.Triangle.productF
#print axioms SHEUnified.Group19.Triangle.productF
#check @SHEUnified.Group19.Triangle.first_retains
#print axioms SHEUnified.Group19.Triangle.first_retains
#check @SHEUnified.Group19.Triangle.second_retains
#print axioms SHEUnified.Group19.Triangle.second_retains
#check @SHEUnified.Group19.Triangle.together
#print axioms SHEUnified.Group19.Triangle.together
#check @SHEUnified.Group19.Triangle.whitePair
#print axioms SHEUnified.Group19.Triangle.whitePair
#check @SHEUnified.Group19.Triangle.markedPair
#print axioms SHEUnified.Group19.Triangle.markedPair
#check @SHEUnified.Group19.Triangle.noise_comap
#print axioms SHEUnified.Group19.Triangle.noise_comap
#check @SHEUnified.Group19.Triangle.measure_read
#print axioms SHEUnified.Group19.Triangle.measure_read
#check @SHEUnified.Group19.Triangle.white_copy
#print axioms SHEUnified.Group19.Triangle.white_copy
#check @SHEUnified.Group19.Triangle.marked_copy
#print axioms SHEUnified.Group19.Triangle.marked_copy
#check @SHEUnified.Group19.Triangle.retained_white
#print axioms SHEUnified.Group19.Triangle.retained_white
#check @SHEUnified.Group19.Triangle.retained_marked
#print axioms SHEUnified.Group19.Triangle.retained_marked
