import MarkRead
import MarkedSites

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

open Unified.Stable
variable [F.IsComplete P] [F.IsRightContinuous] {α : Stable.Index} {N : MarkedPRM α P F}
    {I : Finset ℤ} {M : Model I} {x : Ω → State I} {s t T : ℝ≥0}
    {X Y : Ω → Unified.Theory11.Path I} {r : Ω → ℝ≥0} {K : ℝ} {S : Strip} {k : ℕ}

variable {ι : Type*} [Countable ι] {A : Set ℝ}

theorem tape_causal (M : Model I) (α : Stable.Index) (a : State I)
    {b : ℝ≥0} {v w : MarkTape I}
    (h : ∀ i, (v i).restrict (Ioc (0:ℝ≥0) b ×ˢ univ) =
      (w i).restrict (Ioc (0:ℝ≥0) b ×ˢ univ)) :
    EqOn (tapePath M α a v) (tapePath M α a w) (Iic b) := by
  intro u hu
  have e (m q : ℕ) : tapeHits (schemes M α ⌈u⌉₊ m) (min ⌈u⌉₊ u) q v =
      tapeHits (schemes M α ⌈u⌉₊ m) (min ⌈u⌉₊ u) q w := by
    funext B
    have hx (i : I) (δ K : ℝ) :
        v i (testMark i (min ⌈u⌉₊ u) δ K B) = w i (testMark i (min ⌈u⌉₊ u) δ K B) := by
      let U := testMark i (min ⌈u⌉₊ u) δ K B
      have sub : U ⊆ Ioc (0:ℝ≥0) b ×ˢ (univ : Set ℝ) := fun p hp =>
        ⟨⟨hp.1.1.1,hp.1.1.2.trans ((min_le_right _ _).trans hu)⟩,mem_univ _⟩
      have eq := congrArg (fun ν : Measure (ℝ≥0 × ℝ) => ν U) (h i)
      have hm : MeasurableSet U := testMark_meas ..
      rw [Measure.restrict_apply hm,Measure.restrict_apply hm,inter_eq_self_of_subset_left sub] at eq
      exact eq
    simp only [tapeHits,hx]
  simp only [tapePath,tapeCap,e]

theorem marked_at_vector (N : MarkedPRM α P F) (M : Model I) (a : State I) (ha : 0 ≤ a) :
    ∃ X : Ω → Unified.Theory11.Path I, Forever M N (fun _ => 0) (fun _ => a) X ∧
      (∀ᵐ ω ∂P, ∀ s, 0 ≤ X ω s) ∧
      (∀ Z, Forever M N (fun _ => 0) (fun _ => a) Z → X =ᵐ[P] Z) ∧
      (∀ᵐ ω ∂P, ∀ s, X ω s = tapePath M α a (siteMarks M (N.N ω)) s) ∧
      ∀ i : I, ∃ R, Compensated N (whole M i X) R ∧ Adapted F R ∧
        (∀ ω, IsCadlag (fun s => R s ω)) ∧
        ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → X ω t i = X ω s i +
          (∫ u in Ioc s t, heat M (X ω u) i ∂Unified.Theory11.clock) + (R t ω - R s ω) := by
  have hτ : IsStoppingTime F (fun _ => ((0:ℝ≥0) : WithTop ℝ≥0)) := isStoppingTime_const F _
  obtain ⟨X,hX⟩ := forever_exists (τ := fun _ => (0:ℝ≥0)) hτ N M (a := fun _ => a)
    measurable_const
  refine ⟨X,hX,?_,?_,?_,?_⟩
  · filter_upwards [forever_order hτ hX hX] with ω hw s
    exact (hw le_rfl s bot_le).2 ha
  · intro Z hZ
    filter_upwards [forever_unique hτ hX hZ] with ω hw
    exact funext fun s => hw (show s ∈ Ici (0:ℝ≥0) from mem_Ici.mpr (show (0:ℝ≥0) ≤ s from bot_le))
  · filter_upwards [read_zero M a N hX] with ω hw s
    rw [tapePath_eq]
    exact hw s
  · intro i
    obtain ⟨R,hR,ad,c,h⟩ := forever_increments hX i
    exact ⟨R,hR,ad,c,h.mono fun ω e s t => e s t bot_le⟩

abbrev JumpFamily (ι Ω : Type*) :=
  ι → (q : ℕ) → Ω → Unified.Theory11.Path (sites (q+2))

theorem marked_common (N : MarkedPRM α P F) (T : ℝ≥0)
    (hA : Bornology.IsBounded A) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (μ : ι → FiniteMeasure ℝ) :
    let L := fun q => markedModel A (Nat.succ_pos (q+1)) hξ hg hg'
    let b := fun i q => seed (q+2) (μ i)
    ∃ (X : JumpFamily ι Ω) (S : Strip),
      (∀ i q, Forever (L q) N (fun _ => 0) (fun _ => b i q) (X i q)) ∧
      (∀ᵐ ω ∂P, ∀ i q, ∀ s, 0 ≤ X i q ω s ∧
        X i q ω s = tapePath (L q) α (b i q) (siteMarks (L q) (N.N ω)) s ∧
        ∀ j, b i q ≤ b j q → X i q ω s ≤ X j q ω s) ∧
      Tendsto (fun k => P (clearMarks N S k)ᶜ) atTop (𝓝 0) ∧
      ∀ k : ℕ, ∃ Y : JumpFamily ι Ω,
        (∀ i q, After (L q) N (fun _ => 0) (T+T) ((k:ℝ)+1) (fun _ => b i q) (Y i q)) ∧
        ∀ᵐ ω ∂P, ω ∈ clearMarks N S k → ∀ i q, ∀ s ≤ T, X i q ω s = Y i q ω s := by
  intro L b
  have pos (i : ι) (q : ℕ) : 0 ≤ b i q := fun _ => div_nonneg measureReal_nonneg (by positivity)
  choose X hX hp _ hr _ using fun i q => marked_at_vector N (L q) (b i q) (pos i q)
  obtain ⟨S,hS⟩ := covers_all_grids T hA hξ hg hg'
  refine ⟨X,S,hX,?_,clear_tail N S,?_⟩
  · have ho (i q j) := forever_order (isStoppingTime_const F 0) (hX i q) (hX j q)
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hp i),
      ae_all_iff.mpr fun i => ae_all_iff.mpr (hr i),
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun q => ae_all_iff.mpr (ho i q)] with ω h r o i q s
    exact ⟨h i q s,r i q s,fun j e => (o i q j e s bot_le).1⟩
  · intro k
    choose Y hY e using fun i q => cleared_realization (hX i q) (hS _ _) k
    refine ⟨Y,hY,?_⟩
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (e i)] with ω hw hc i q
    exact hw i q hc

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.tape_causal
#print axioms Unified.Theory12.DC30.tape_causal
#check Unified.Theory12.DC30.marked_at_vector
#print axioms Unified.Theory12.DC30.marked_at_vector
#check Unified.Theory12.DC30.marked_common
#print axioms Unified.Theory12.DC30.marked_common
