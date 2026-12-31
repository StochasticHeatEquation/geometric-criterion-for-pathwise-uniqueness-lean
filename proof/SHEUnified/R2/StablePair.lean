import SHEUnified.R2.InsertionAtoms
import SHEUnified.R2.StableLinearCapRemoval

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable Unified.Tail
open scoped Unified.Conv

/-- A full solution on its given probability space. Full includes
predictability, pathwise square integrability, the equation at every
prefix, all positive marks and zero potential. -/
def StableEvolution
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F)
    (A : Option (ℝ × ℝ)) (T : ℝ≥0) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (ξ : Ω → FiniteMeasure ℝ) (R : StableSources F T)
    (Y : ℝ≥0 → Ω → FiniteMeasure ℝ) : Prop :=
  let G := givenField A ξ R
  let K := stableTest A
  let Z := givenStart A ξ R
  Adapted F Y ∧ Full D (stableHeat A) T univ c u G ∧
  (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
    0 ≤ u p.1 ω p.2 ∧ (p.2 ∉ spatialDomain A → u p.1 ω p.2 = 0)) ∧
  (∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → p.1 ∈ Ioc 0 T →
    0 ≤ u p.1 ω p.2.1 ∧ (p.2.1 ∉ spatialDomain A → u p.1 ω p.2.1 = 0)) ∧
  (∀ s ≤ T, FullFormulas D s univ c u (Y s) (K s) (Z s) ∧
    ∀ᵐ ω ∂P, ∀ᵐ x ∂(Y s ω).toMeasure, x ∈ spatialDomain A) ∧
  ∀ S ≤ T, ∀ w, HorizonFull D (stableHeat A) S univ c w G →
    (∀ᵐ ω ∂P, ∀ᵐ p ∂box S univ, u p.1 ω p.2 = w p.1 ω p.2) ∧
    ∀ s ≤ S, ∀ N, FullFormulas D s univ c w N (K s) (Z s) → Y s =ᵐ[P] N

theorem stable_at_marks
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F) {T : ℝ≥0}
    {u : ℝ≥0 → Ω → ℝ → ℝ} (hp : PredictableField F u)
    {V : Set ℝ} (hv : MeasurableSet V)
    (hi : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ u p.1 ω p.2 ∧ (p.2 ∉ V → u p.1 ω p.2 = 0)) :
    ∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → p.1 ∈ Ioc 0 T →
      0 ≤ u p.1 ω p.2.1 ∧ (p.2.1 ∉ V → u p.1 ω p.2.1 = 0) := by
  classical
  let w := fun s ω y => if y ∈ V then |u s ω y| else 0
  have hw : PredictableField F w := by
    letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hm : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => u z.1.1 z.1.2 z.2) := hp
    have ha : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => |u z.1.1 z.1.2 z.2|) := by
      simpa only [Real.norm_eq_abs] using hm.norm
    exact Measurable.ite (measurable_snd hv) ha measurable_const
  have he : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 = w p.1 ω p.2 := by
    filter_upwards [hi] with ω h
    filter_upwards [h] with p h'
    by_cases hy : p.2 ∈ V
    · simp [w,hy,abs_of_nonneg h'.1]
    simp [w,hy,h'.2 hy]
  filter_upwards [predictable_equal_at_atoms D hp hw he] with ω h p ha ht
  rw [h p ha ht]
  by_cases hy : p.2.1 ∈ V
  · simp [w,hy,abs_nonneg]
  simp [w,hy]

theorem stable_evolution_of_removal
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F) {T : ℝ≥0} {U : Set ℝ}
    {hu : MeasurableSet U} {hb : Bornology.IsBounded U}
    {A : Option (ℝ × ℝ)} {c : ℝ≥0 → Ω → ℝ → ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {R : StableSources F T}
    {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ}
    (h : StableLinearCapRemoval D hu hb A T c ξ R H X)
    (hn : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ H i p.1 ω p.2) :
    StableEvolution D A T c (patch (capTime D hu hb) H) ξ R
      (stateProcess (capTime D hu hb) T X) := by
  obtain ⟨had,hp,_,he,_,ho,_,hx,huni,hpos,_⟩ := h
  have hi := ((hpos hn).and ho).mono fun _ hw => hw.1.and hw.2
  have hm : MeasurableSet (spatialDomain A) := by
    cases A with
    | none => exact MeasurableSet.univ
    | some I => exact measurableSet_Ioo
  refine ⟨had,he,hi,stable_at_marks D hp hm hi,?_,huni⟩
  intro s hs
  exact ⟨(hx s hs).1,(hx s hs).2.2.1⟩

/-- Choose the paired measures at each deterministic time *after* fixing
both complete families of fields. The probability space, multiplier and
driver of the two equations are identical. -/
theorem stable_pair_from_caps
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {T : ℝ≥0} {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    (A : Option (ℝ × ℝ)) {c : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ}
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    {ξ ν : Ω → FiniteMeasure ℝ} (hξ : Measurable[F 0] ξ) (hν : Measurable[F 0] ν)
    (R Q : StableSources F T)
    {H K : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    (hH : ∀ i : ℕ, HorizonCap D (stableHeat A) T U (i+1 : ℝ) c (H i) (givenField A ξ R))
    (hK : ∀ i : ℕ, HorizonCap D (stableHeat none) T U (i+1 : ℝ) c (K i) (givenField none ν Q))
    (hf : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ H i p.1 ω p.2 ∧ H i p.1 ω p.2 ≤ K i p.1 ω p.2)
    (hread : ∀ s ≤ T, ∃ X N : ℕ → Ω → FiniteMeasure ℝ,
      CapFormulas D s U c H X (stableTest A s) (givenStart A ξ R s) ∧
      CapFormulas D s U c K N (stableTest none s) (givenStart none ν Q s) ∧
      ∀ i, ∀ᵐ ω ∂P, (X i ω).toMeasure ≤ (N i ω).toMeasure) :
    ∃ u v Y Z, StableEvolution D A T c u ξ R Y ∧ StableEvolution D none T c v ν Q Z ∧
      ∀ s ≤ T, Ordered P T (Y s) (Z s) u v := by
  have ready : ∀ s : ℝ≥0, ∃ X N : ℕ → Ω → FiniteMeasure ℝ, s ≤ T →
      CapFormulas D s U c H X (stableTest A s) (givenStart A ξ R s) ∧
      CapFormulas D s U c K N (stableTest none s) (givenStart none ν Q s) ∧
      ∀ i, ∀ᵐ ω ∂P, (X i ω).toMeasure ≤ (N i ω).toMeasure := by
    intro s
    by_cases hs : s ≤ T
    · obtain ⟨X,N,h⟩ := hread s hs
      exact ⟨X,N,fun _ => h⟩
    exact ⟨0,0,fun h => (hs h).elim⟩
  choose X N hx using ready
  have hl := stable_linear_cap_removal D hu hb A pc hL hbound hξ R hH
    (X := X) (fun s hs => (hx s hs).1)
  have hr := stable_linear_cap_removal D hu hb none pc hL hbound hν Q hK
    (X := N) (fun s hs => (hx s hs).2.1)
  have hp := stable_evolution_of_removal D hl (fun i =>
    (hf i).mono fun _ hw => hw.mono fun _ h => h.1)
  have hq := stable_evolution_of_removal D hr (fun i =>
    (hf i).mono fun _ hw => hw.mono fun _ h => h.1.trans h.2)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hord,_⟩ := hl
  exact ⟨_,_,_,_,hp,hq,hord K N hf (fun s hs => (hx s hs).2.2)⟩

end SHEUnified.R2
