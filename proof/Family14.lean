import Space14
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

open Real
variable (P : Gen.Par) (ha : 0 < a) (A : Suite)
    {ρ : ℝ × Ω → ℝ → ℝ} {z : ℝ × Ω} {h x : ℝ}

open scoped ContDiff
variable {I : Type} {u₁ v : I → ℝ}

def UB (f : I → ℝ) : Prop := ∃ B : ℝ, 0 ≤ B ∧ ∀ i, |f i| ≤ B

theorem UB.c (a : ℝ) : UB (fun _ : I => a) :=
  ⟨|a|,abs_nonneg _, fun _ => le_rfl⟩

theorem UB.add (f : UB u₁) (g : UB v) : UB (fun i => u₁ i + v i) := by
  obtain ⟨B,b,h⟩ := f
  obtain ⟨C,c,k⟩ := g
  exact ⟨B+C,add_nonneg b c, fun i => (abs_add_le _ _).trans (add_le_add (h i) (k i))⟩

theorem UB.sub (f : UB u₁) (g : UB v) : UB (fun i => u₁ i - v i) := by
  obtain ⟨B,b,h⟩ := f
  obtain ⟨C,c,k⟩ := g
  exact ⟨B+C,add_nonneg b c, fun i => (abs_sub _ _).trans (add_le_add (h i) (k i))⟩

theorem UB.mul (f : UB u₁) (g : UB v) : UB (fun i => u₁ i * v i) := by
  obtain ⟨B,b,h⟩ := f
  obtain ⟨C,c,k⟩ := g
  refine ⟨B*C,mul_nonneg b c, fun i => ?_⟩
  rw [abs_mul];exact mul_le_mul (h i) (k i) (abs_nonneg _) b

theorem UB.sq (f : UB u₁) : UB (fun i => u₁ i ^ 2) := by
  simp only [pow_two]; exact f.mul f

theorem UB.dt (f : UB u₁) (c : ℝ) : UB (fun i => u₁ i / c) := by
  simp only [div_eq_mul_inv]; exact f.mul (UB.c _)

theorem UB.div (f : UB u₁) {δ : ℝ} (hp : 0 < δ) (h : ∀ i, δ ≤ v i) :
    UB (fun i => u₁ i / v i) := by
  obtain ⟨B,b,hb⟩ := f
  refine ⟨B/δ,by positivity, fun i => ?_⟩
  rw [abs_div,abs_of_pos (hp.trans_le (h i))]
  exact (div_le_div_of_nonneg_right (hb i) (hp.trans_le (h i)).le).trans
    (div_le_div_of_nonneg_left b hp (h i))

theorem UB.sharp (hv : ∀ i, 0 < v i) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    UB (fun i => P.sharp f (v i)) := by
  obtain ⟨B,h,b⟩ := P.sharpBound hf
  exact ⟨B,h,fun i => b _ (hv i)⟩

theorem UB.agree (h : UB u₁) (e : ∀ i, v i = u₁ i) : UB v := funext e ▸ h

structure Panel (P : Gen.Par) (a b δ L : ℝ) where
  r : ℝ → ℝ
  x : ℝ
  h : ℝ
  inside : h ∈ Icc a b
  hi : Integrable r
  mass : (ac r).real univ ≤ L
  lower : δ ≤ P.q1 r x h

variable {b δ L : ℝ}
instance panel_finite (v : Panel P a b δ L) : IsFiniteMeasure (ac v.r) :=
  isFiniteMeasure_withDensity_ofReal v.hi.hasFiniteIntegral

theorem massEst {m : Measure ℝ} [IsFiniteMeasure m] {f : ℝ → ℝ}
    {K : ℝ} (hl : m.real univ ≤ L) (hk : 0 ≤ K) (h : ∀ x, |f x| ≤ K) :
    |∫ x, f x ∂m| ≤ K*L := by
  rw [← Real.norm_eq_abs]
  have he := norm_integral_le_of_norm_le_const (μ := m) (f := f) (C := K)
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs];exact h x)
  exact he.trans (by first | exact mul_le_mul_of_nonneg_left hl hk | rw [mul_comm]; exact mul_le_mul_of_nonneg_left hl hk)
