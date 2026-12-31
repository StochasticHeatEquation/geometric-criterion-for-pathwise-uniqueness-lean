import L13Predict

/- Deterministic common partitions; even at horizon zero the averaging
   windows have positive width and the grid can simply repeat zero. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology Unified.Conv
namespace OrderChain.Delayed
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open OrderChain.Discrete (Mesh)
open OrderChain.Innovations (Partition active index selected)
set_option maxHeartbeats 650000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {b : ScalarField Ω} {L T : ℝ}

def width (T : ℝ) (n : ℕ) := (T+1) / (n+1:ℝ)

def time (T : ℝ) (n j : ℕ) := min T (j * width T n)

lemma pos (hT : 0 ≤ T) (n : ℕ) : 0 < width T n := by
  unfold width
  positivity

lemma small (T : ℝ) : Tendsto (width T) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (T+1)
  simp only [← mul_div_assoc,mul_one,mul_zero] at h
  exact h

lemma mono (hT : 0 ≤ T) (n j : ℕ) : time T n j ≤ time T n (j+1) := by
  apply min_le_min le_rfl
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) (pos hT n).le

lemma grid (hT : 0 ≤ T) : Rank.Grid T (time T) (width T) := by
  refine ⟨?_,?_,small T⟩
  · intro n j
    exact ⟨le_min hT (mul_nonneg (Nat.cast_nonneg _) (pos hT n).le), min_le_left _ _⟩
  intro n j
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (mono hT n j)),sub_le_iff_le_add]
  unfold time
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  rcases le_total T (j * width T n) with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left (pos hT n).le)
  rw [min_eq_right h,add_comm (width T n)]
  exact min_le_right _ _

def mesh (P : Measure Ω) (T : ℝ≥0) (hp : PredictableField F b) (hl : 0 ≤ L)
    (hb : ∀ s ω y, |b s ω y| ≤ L) : Mesh P where
  horizon := T
  time := time T
  step := width T
  N n := n + 1
  grid := grid T.coe_nonneg
  mono n j _ := mono T.coe_nonneg n j
  b ω n j := value b (time T n j) (width T n) ω
  L := L
  nonneg := hl
  bound := ae_of_all _ fun ω n _j y => bounded (fun r => hb r.toNNReal ω y)
    _ _ (pos T.coe_nonneg n).le
  meas := ae_of_all _ fun ω _ _ => spatial hp _ _ ω

variable (P : Measure Ω) (U : ℝ≥0) (hp : PredictableField F b) (hl : 0 ≤ L)
    (hb : ∀ s ω y, |b s ω y| ≤ L)

lemma partition : Partition (mesh P U hp hl hb) := by
  constructor
  · intro n
    change (time U n 0).toNNReal = 0
    simp [time]
  intro n
  change (time U n (n+1)).toNNReal = (U:ℝ).toNNReal
  unfold time width
  rw [Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ (by positivity),
    min_eq_left (le_add_of_nonneg_right zero_le_one)]

lemma simple : Propagation.Simple F (mesh P U hp hl hb) := by
  constructor
  · intro n j _
    exact adapted hp (time U n j) (width U n)
  intro ω n j y
  exact bounded (f:=fun r => b r.toNNReal ω y) (fun r => hb r.toNNReal ω y) _ _
    (pos U.coe_nonneg n).le

end OrderChain.Delayed
#check OrderChain.Delayed.mesh
#print axioms OrderChain.Delayed.partition
#print axioms OrderChain.Delayed.simple
