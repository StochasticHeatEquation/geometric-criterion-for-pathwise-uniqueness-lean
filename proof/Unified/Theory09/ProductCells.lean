import Unified.Theory09.StoppedCoord

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}

def driftCell (X : Paths.Process Ω) (σ : Ω → WithTop ℝ≥0) (f g : ℝ → ℝ)
    (l r : ℝ) : Ω → ℝ :=
  (driftAt X σ f r - driftAt X σ f l) * readAt X σ g r

def correction (X : Paths.Process Ω) (σ : Ω → WithTop ℝ≥0) (f g : ℝ → ℝ)
    (l r : ℝ) : Ω → ℝ :=
  (driftAt X σ f r - driftAt X σ f l) * (driftAt X σ g r - driftAt X σ g l)

def productGap (P : Measure Ω) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (σ : Ω → WithTop ℝ≥0) (f g : ℝ → ℝ) (r : ℝ) :=
  (∫ ω, readAt X σ f r ω * readAt X σ g r ω ∂P) -
    ∫ ω, stoppedProcess (residual μ X f) σ r.toNNReal ω *
      stoppedProcess (residual μ X g) σ r.toNNReal ω ∂P

theorem orthogonal_step {M : ℝ≥0 → Ω → ℝ} {V : Ω → ℝ} {l r : ℝ≥0}
    (hm : Martingale M F P) (hi : ∀ s, MemLp (M s) 2 P)
    (hv : StronglyMeasurable[F l] V) (hb : MemLp V 2 P) (hle : l ≤ r) :
    Integrable (V * (M r - M l)) P ∧ (∫ ω, (V * (M r - M l)) ω ∂P) = 0 := by
  have he : (∫ ω, (V * M r) ω ∂P) = ∫ ω, (V * M l) ω ∂P := by
    refine (integral_condExp (μ := P) (f := V * M r) (F.le l)).symm.trans
      (integral_congr_ae ((condExp_mul_of_stronglyMeasurable_left hv
        (hb.integrable_mul (hi r)) (hm.integrable r)).trans ?_))
    filter_upwards [hm.2 hle] with ω hω
    simp only [Pi.mul_apply,hω]
  refine ⟨hb.integrable_mul ((hi r).sub (hi l)),?_⟩
  erw [mul_sub,integral_sub (hb.integrable_mul (hi r)) (hb.integrable_mul (hi l)),he,sub_self]

variable [F.IsRightContinuous] [F.IsComplete P]

/-- Subtract the martingale product at both ends. The two remaining
martingale increments have left-measurable coefficients. -/
theorem product_step (S : Gaussian.Solution W γ μ X u) (ha : 0 < a) (n : ℕ)
    (T t : ℝ≥0) (hf : Gaussian.IsTest f) (hg : Gaussian.IsTest g)
    {l r : ℝ} (hle : l ≤ r) :
    let σ := shapeStop X u a (2*γ) n T t
    let U := productGap P μ X σ f g
    Integrable (driftCell X σ f g l r) P ∧ Integrable (driftCell X σ g f l r) P ∧
    Integrable (correction X σ f g l r) P ∧
    (∫ ω, driftCell X σ f g l r ω ∂P) + (∫ ω, driftCell X σ g f l r ω ∂P) -
      (∫ ω, correction X σ f g l r ω ∂P) = U r - U l := by
  intro σ U
  obtain ⟨hm,hi,hf'⟩ := coord_data S ha n T t hf
  obtain ⟨hn,hj,hg'⟩ := coord_data S ha n T t hg
  let M := stoppedProcess (residual μ X f) σ
  let N := stoppedProcess (residual μ X g) σ
  let V := (fun _ : Ω => Gaussian.pair μ f) + driftAt X σ f l
  let W' := (fun _ : Ω => Gaussian.pair μ g) + driftAt X σ g l
  obtain ⟨ha₁,he₁⟩ := orthogonal_step (V := V) hn hj
    (stronglyMeasurable_const.add (hf' l).2.2) ((memLp_const _).add (hf' l).2.1)
    (Real.toNNReal_mono hle)
  obtain ⟨ha₂,he₂⟩ := orthogonal_step (V := W') hm hi
    (stronglyMeasurable_const.add (hg' l).2.2) ((memLp_const _).add (hg' l).2.1)
    (Real.toNNReal_mono hle)
  have hd := (hf' r).2.1.sub (hf' l).2.1
  have he := (hg' r).2.1.sub (hg' l).2.1
  have hc : Integrable (driftCell X σ f g l r) P := hd.integrable_mul (hg' r).1
  have hk : Integrable (driftCell X σ g f l r) P := he.integrable_mul (hf' r).1
  have hx : Integrable (correction X σ f g l r) P := hd.integrable_mul he
  refine ⟨hc,hk,hx,?_⟩
  have hy (s : ℝ) : Integrable (fun ω => readAt X σ f s ω * readAt X σ g s ω) P :=
    (hf' s).1.integrable_mul (hg' s).1
  have hz (s : ℝ) : Integrable (fun ω => M s.toNNReal ω * N s.toNNReal ω) P :=
    (hi _).integrable_mul (hj _)
  unfold U productGap
  erw [← integral_add hc hk,← integral_sub (hc.add hk) hx,
    ← integral_sub (hy r) (hz r),← integral_sub (hy l) (hz l),
    ← integral_sub ((hy r).sub (hz r)) ((hy l).sub (hz l))]
  let D := fun ω => driftCell X σ f g l r ω + driftCell X σ g f l r ω -
    correction X σ f g l r ω
  have hd' : Integrable D P := (hc.add hk).sub hx
  have hh : (∫ ω, D ω ∂P) = ∫ ω, D ω + (V * (N r.toNNReal - N l.toNNReal)) ω +
      (W' * (M r.toNNReal - M l.toNNReal)) ω ∂P := by
    erw [integral_add (hd'.add ha₁) ha₂,integral_add hd' ha₁,he₁,he₂,add_zero,add_zero]
  apply hh.trans
  apply integral_congr_ae
  filter_upwards with ω
  simp only [D,driftCell,correction,V,W',M,N,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,split_read μ]
  ring

theorem product_partition (S : Gaussian.Solution W γ μ X u) (ha : 0 < a) (n : ℕ)
    (T t : ℝ≥0) (hf : Gaussian.IsTest f) (hg : Gaussian.IsTest g)
    (k : ℕ) {l r : ℝ} (hle : l ≤ r) :
    let σ := shapeStop X u a (2*γ) n T t
    let U := productGap P μ X σ f g
    Integrable (cells (driftCell X σ f g) k l r) P ∧
    Integrable (cells (driftCell X σ g f) k l r) P ∧
    Integrable (cells (correction X σ f g) k l r) P ∧
    (∫ ω, cells (driftCell X σ f g) k l r ω ∂P) +
      (∫ ω, cells (driftCell X σ g f) k l r ω ∂P) -
      (∫ ω, cells (correction X σ f g) k l r ω ∂P) = U r - U l := by
  induction k generalizing l r with
  | zero => exact product_step S ha n T t hf hg hle
  | succ k ih =>
    obtain ⟨h₁,h₂,h₃,he⟩ := ih (show l ≤ (l+r)/2 by linarith)
    obtain ⟨h₄,h₅,h₆,hd⟩ := ih (show (l+r)/2 ≤ r by linarith)
    intro σ U
    refine ⟨h₁.add h₄,h₂.add h₅,h₃.add h₆,?_⟩
    simp only [cells,Pi.add_apply]
    rw [integral_add h₁ h₄,integral_add h₂ h₅,integral_add h₃ h₆]
    exact (show ∀ x y z a b c u v w : ℝ, x + y - z = v - u → a + b - c = w - v →
      x + a + (y + b) - (z + c) = w - u by intros; linarith) _ _ _ _ _ _ _ _ _ he hd

end Unified.Theory09
