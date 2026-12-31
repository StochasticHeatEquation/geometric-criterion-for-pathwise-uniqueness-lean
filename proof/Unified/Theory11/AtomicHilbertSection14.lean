import Unified.Theory11.AtomicHilbertDescent14
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/- Recover a physical version from any extension with an outer-probability-preserving projection. For each coordinate
   take a deterministic subsequence with summable outer errors. A single
   section then works for every coordinate and every time. -/
noncomputable section
open MeasureTheory Set Filter Unified.Stable Unified.Tail
open scoped NNReal ENNReal Topology RealInnerProductSpace
namespace SHEG14.Selected

variable {Ω U E : Type*} [m : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {P : Measure Ω} {R : Measure U} {ρ : U → Ω}
    {n : ℕ} {N : Ω → Measure Point} {T : ℝ≥0}

theorem UCP.fiber {f : Ω → Point → ℝ} {I : ℝ≥0 → U → ℝ}
    (h : UCP n R (fun z => N (ρ z)) (fun z => f (ρ z)) I) :
    ∃ G : Set (U), (∀ᵐ z ∂R, z ∈ G) ∧
      ∀ z ∈ G, ∀ w ∈ G, ρ z = ρ w → ∀ t, I t z = I t w := by
  let ε := fun k : ℕ => 1 / ((k:ℝ) + 1)
  let B := fun (k j : ℕ) => {z : U | ∃ t ≤ (k:ℝ≥0),
    ε k < |compensatedPiece (rate n) (N (ρ z)) (f (ρ z)) j t - I t z|}
  have step (k : ℕ) : ∃ j, R (B k j) < (2:ℝ≥0∞)⁻¹ ^ k :=
    ((h k (ε k) (by unfold ε; positivity)).eventually (gt_mem_nhds
      (show (0:ℝ≥0∞) < 2⁻¹ ^ k from pos_iff_ne_zero.mpr (pow_ne_zero k (ENNReal.inv_ne_zero.mpr (by norm_num)))))).exists
  choose j hj using step
  have hs : (∑' k, R (B k (j k))) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k => (hj k).le)
    rw [ENNReal.tsum_geometric_two]
    norm_num
  refine ⟨{z | ∀ᶠ k in atTop, z ∉ B k (j k)}, ae_eventually_notMem hs, ?_⟩
  intro z hz w hw he t
  have hlim (x : U) (hx : ∀ᶠ k in atTop, x ∉ B k (j k)) :
      Tendsto (fun k => compensatedPiece (rate n) (N (ρ x)) (f (ρ x)) (j k) t) atTop (𝓝 (I t x)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have ht : ∀ᶠ k : ℕ in atTop, t ≤ (k:ℝ≥0) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)
    filter_upwards [ht,hx,tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hδ)] with k hk hx' hδ'
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (le_of_not_gt fun h' => hx' ⟨t,hk,h'⟩) hδ'
  have h1 := hlim z hz
  rw [he] at h1
  exact tendsto_nhds_unique h1 (hlim w hw)

theorem section_of_fibers [Zero E] {ι : Type*} [Countable ι] {A : ℝ≥0 → U → E}
    (G : ι → Set U) (hg : ∀ i, ∀ᵐ z ∂R, z ∈ G i)
    (eq : ∀ z w : U, (∀ i, z ∈ G i) → (∀ i, w ∈ G i) →
      ρ z = ρ w → ∀ t, A t z = A t w) :
    ∃ M : ℝ≥0 → Ω → E, ∀ᵐ z ∂R, ∀ t, A t z = M t (ρ z) := by
  classical
  let good := fun ω w => ρ w = ω ∧ ∀ i, w ∈ G i
  let M := fun t ω => if h : ∃ w, good ω w then A t h.choose else 0
  refine ⟨M,?_⟩
  filter_upwards [ae_all_iff.mpr hg] with z hz t
  have h : ∃ w, good (ρ z) w := ⟨z,rfl,hz⟩
  dsimp only [M]
  rw [dif_pos h]
  exact eq z h.choose hz h.choose_spec.2 h.choose_spec.1.symm t

variable {ι : Type*} [Countable ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {b : HilbertBasis ι ℝ E} {H : ℝ≥0 → Ω → ℝ → E}

theorem read_section (d : Projection R P ρ) {A : ℝ≥0 → U → E}
    (h : HilbertRead n R (fun z => N (ρ z)) b (up ρ H) T A) :
    ∃ M, HilbertRead n P N b H T M ∧ ∀ᵐ z ∂R, ∀ t, A t z = M t (ρ z) := by
  choose G hg he using fun i => UCP.fiber
    (f:=fun ω => marksRead (fun s y => component b H i s ω y) T) (h i)
  have hf : ∀ z w : U, (∀ i, z ∈ G i) → (∀ i, w ∈ G i) →
      ρ z = ρ w → ∀ t, A t z = A t w := by
    intro z w hz hw hzw t
    apply b.repr.injective
    ext i
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply]
    exact he i z (hz i) w (hw i) hzw t
  obtain ⟨M,hy⟩ := section_of_fibers G hg hf
  refine ⟨M, (read_project_iff d).mp ?_, hy⟩
  exact h.change (EventuallyEq.refl _ _) hy

variable [IsProbabilityMeasure P] [IsProbabilityMeasure R] {F : Filtration ℝ≥0 m}
    {F' : Filtration ℝ≥0 mU}
    [F'.IsComplete R] [F'.IsRightContinuous] {a : Index}
    {D : MarkedPRM a R F'} {hn : 0 < n}

theorem physical_of_extension (b : HilbertBasis ι ℝ E)
    (d : Projection R P ρ) (couple : (fun z => N (ρ z)) =ᵐ[R] noise D hn)
    (base : ∀ t, Measurable[F' t, F t] ρ)
    (p : Pred F H) (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) :
    ∃ M, HilbertRead n P N b H T M ∧ Noise.Estimates P F M H T 2 1 6400 ∧
      ∀ J, HilbertRead n P N b H T J → ∀ᵐ ω ∂P, ∀ t, M t ω = J t ω := by
  obtain ⟨A,_,hA,_,ha⟩ := (construct b D hn (up_pred base p) (up_finite d hf)).2
  obtain ⟨M,hM,he⟩ := read_section (H:=H) d
    (hA.change (J:=A) couple.symm (ae_of_all _ fun _ _ => rfl))
  refine ⟨M,hM,descent d couple base p hf hM,?_⟩
  intro J hJ
  apply (d.ae (B:=fun ω => ∀ t, M t ω = J t ω)).mp
  filter_upwards [he,ha _ (extend_read d couple hJ)] with z h1 h2 t
  exact (h1 t).symm.trans (h2 t)

end SHEG14.Selected
