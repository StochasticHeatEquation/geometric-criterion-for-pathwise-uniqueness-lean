import Unified.Local16.HilbertMax

/-! Simultaneous finite-window, finite-range approximation of predictable
Hilbert fields, without requiring the integrand to have bounded support. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Vector

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {E : Type*} [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {H : Ω × Point → E}

def Pred (F : Filtration ℝ≥0 m) (H : Ω × Point → E) :=
  Measurable[F.predictable.prod inferInstance]
    (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => H (p.1.2,p.1.1,p.2))

omit [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E] in
theorem Pred.measurable (h : Pred F H) : Measurable H :=
  by
    have he := Measurable.comp h (pred_rearrange (F := F))
    exact he

def quantize (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (n : ℕ) :=
  SimpleFunc.approxOn (id : E → E) measurable_id univ 0 (mem_univ _) n

def grid (a : Index) (H : Ω × Point → E) (n : ℕ) (z : Ω × Point) :=
  (univ ×ˢ (exhaustion a n).carrier).indicator (fun x => quantize E n (H x)) z

omit m in
theorem grid_bound (a : Index) (H : Ω × Point → E) (n : ℕ) (z : Ω × Point) :
    ‖grid a H n z‖ ≤ ‖H z‖ + ‖H z‖ := by
  unfold grid
  by_cases hz : z ∈ univ ×ˢ (exhaustion a n).carrier
  · rw [indicator_of_mem hz]
    exact SimpleFunc.norm_approxOn_zero_le measurable_id (mem_univ (0:E)) (H z) n
  · rw [indicator_of_notMem hz,norm_zero]
    positivity

omit m in
theorem grid_limit (a : Index) (H : Ω × Point → E) (z : Ω × Point) :
    Tendsto (fun n => grid a H n z) atTop (𝓝 (H z)) := by
  have ht : Tendsto (fun n => quantize E n (H z)) atTop (𝓝 (H z)) :=
    SimpleFunc.tendsto_approxOn measurable_id (mem_univ (0:E)) (subset_closure (mem_univ _))
  obtain ⟨n,hn⟩ := mem_iUnion.mp (show z.2 ∈ ⋃ n, spanningSets (intensity a) n by simp)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop n] with k hk
  exact (indicator_of_mem (show z ∈ univ ×ˢ (exhaustion a k).carrier from
    ⟨mem_univ _,monotone_spanningSets _ hk hn⟩) (fun x => quantize E k (H x))).symm

theorem grid_meas (a : Index) (hm : Measurable H) (n : ℕ) : Measurable (grid a H n) :=
  ((quantize E n).measurable.comp hm).indicator
    (MeasurableSet.univ.prod (exhaustion a n).measurable)

open scoped Classical in
def cell (a : Index) (h : Pred F H) (n : ℕ) (x : E) : Test a F where
  A := exhaustion a n
  k := {z | z.2 ∈ (exhaustion a n).carrier ∧ quantize E n (H z) = x}.indicator (fun _ => 1)
  pred := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have ht : Measurable (fun p : ℝ≥0 × Ω => p.1) := SheTheorem.Picard.predictable_time (F := F)
    have hp : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => (p.1.1,p.2)) :=
      (ht.comp measurable_fst).prodMk measurable_snd
    exact (measurable_const (a := (1:ℝ))).indicator
      ((hp (exhaustion a n).measurable).inter
        (measurableSet_eq_fun ((quantize E n).measurable.comp h) measurable_const))
  binary z := by simp only [indicator]; split <;> simp
  supp z hz := by simp [hz]

theorem partition [InnerProductSpace ℝ E] (a : Index) (h : Pred F H) (n : ℕ) :
    let ι := ↥(quantize E n).range
    let w := fun i : ι => cell a h n i.val
    Pairwise (fun i j => ∀ z, (w i).k z = 0 ∨ (w j).k z = 0) ∧
      grid a H n = Test.elementary w (fun i => i.val) := by
  classical
  intro ι w
  constructor
  · intro i j hij z
    by_cases hi : quantize E n (H z) = i.val
    · have hj : quantize E n (H z) ≠ j.val := fun e => hij (Subtype.ext (hi.symm.trans e))
      right
      simp [w,cell,hj]
    · left
      simp [w,cell,hi]
  · funext z
    let i : ι := ⟨quantize E n (H z),(quantize E n).mem_range_self _⟩
    unfold Test.elementary
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · by_cases hp : z.2 ∈ (exhaustion a n).carrier <;> simp [w,cell,grid,i,hp]
    · intro j _ hji
      have hj : quantize E n (H z) ≠ j.val := fun e => hji (Subtype.ext e.symm)
      simp [w,cell,hj]

end Unified.Local16.Vector
