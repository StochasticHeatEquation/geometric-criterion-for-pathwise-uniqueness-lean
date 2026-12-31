import Unified.Theory09.ProductLimit

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}

def crossCell (M N : ℝ≥0 → Ω → ℝ) (l r : ℝ) :=
  (M r.toNNReal - M l.toNNReal) * (N r.toNNReal - N l.toNNReal)

theorem martingale_cells {M N : ℝ≥0 → Ω → ℝ}
    (hm : Martingale M F P) (hn : Martingale N F P)
    (hi : ∀ s, MemLp (M s) 2 P) (hj : ∀ s, MemLp (N s) 2 P)
    (k : ℕ) {l r : ℝ} (hle : l ≤ r) :
    Integrable (cells (crossCell M N) k l r) P ∧
    (∫ ω, cells (crossCell M N) k l r ω ∂P) =
      (∫ ω, M r.toNNReal ω * N r.toNNReal ω ∂P) -
      (∫ ω, M l.toNNReal ω * N l.toNNReal ω ∂P) := by
  induction k generalizing l r with
  | zero =>
    have hlr := Real.toNNReal_mono hle
    obtain ⟨h₁,e₁⟩ := orthogonal_step hn hj (hm.1 _) (hi _) hlr
    obtain ⟨h₂,e₂⟩ := orthogonal_step hm hi (hn.1 _) (hj _) hlr
    have hd : Integrable (crossCell M N l r) P :=
      ((hi _).sub (hi _)).integrable_mul ((hj _).sub (hj _))
    have hu (s : ℝ) : Integrable (fun ω => M s.toNNReal ω * N s.toNNReal ω) P :=
      (hi _).integrable_mul (hj _)
    refine ⟨hd,?_⟩
    rw [cells,← integral_sub (hu r) (hu l)]
    have he : (∫ ω, crossCell M N l r ω ∂P) =
        ∫ ω, crossCell M N l r ω + (M l.toNNReal * (N r.toNNReal - N l.toNNReal)) ω +
          (N l.toNNReal * (M r.toNNReal - M l.toNNReal)) ω ∂P := by
      erw [integral_add (hd.add h₁) h₂,integral_add hd h₁,e₁,e₂,add_zero,add_zero]
    refine he.trans (integral_congr_ae ?_)
    filter_upwards with ω
    simp only [crossCell,Pi.mul_apply,Pi.sub_apply]
    ring
  | succ k ih =>
    obtain ⟨hl,he⟩ := ih (show l ≤ (l+r)/2 by linarith)
    obtain ⟨hr,hd⟩ := ih (show (l+r)/2 ≤ r by linarith)
    refine ⟨hl.add hr,?_⟩
    simp only [cells,Pi.add_apply]
    rw [integral_add hl hr,he,hd]
    ring

variable [F.IsRightContinuous] [F.IsComplete P]

/-- The expectation of the discrete mixed bracket already equals the
physical contraction on every finite partition in the bisection sequence. -/
theorem gaussian_mesh_cross (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) (hf : Gaussian.IsTest f) (hg : Gaussian.IsTest g) :
    let σ := shapeStop X u a (2*γ) n T t
    let M := fun e => stoppedProcess (residual μ X e) σ
    let Z := fun k => cells (crossCell (M f) (M g)) k 0 t
    let q := 2 * ∫ p, f p.2 * g p.2 * rate u (2*γ) p ∂(stopped P σ).prod volume
    (∀ k, Integrable (Z k) P ∧ (∫ ω, Z k ω ∂P) = q) ∧
    Tendsto (fun k => ∫ ω, Z k ω ∂P) atTop (𝓝 q) := by
  intro σ M Z q
  obtain ⟨hm,hi,_⟩ := coord_data S ha n T t hf
  obtain ⟨hn,hj,_⟩ := coord_data S ha n T t hg
  have h₀ (e : ℝ → ℝ) : M e 0 =ᵐ[P] fun _ => 0 := by
    filter_upwards [S.paths.initial] with ω hω
    change residual μ X e (endTime σ 0 ω) ω = 0
    simp [show endTime σ 0 ω = 0 from le_antisymm (endTime_le ..) bot_le,residual,hω]
  have he (k) : Integrable (Z k) P ∧ (∫ ω, Z k ω ∂P) = q := by
    obtain ⟨hi',he'⟩ := martingale_cells hm hn hi hj k (NNReal.coe_nonneg t)
    refine ⟨hi',he'.trans ?_⟩
    erw [Real.toNNReal_coe,Real.toNNReal_zero,integral_congr_ae ((h₀ f).mul (h₀ g))]
    simpa using physical_cross S ha n T t hf hg
  exact ⟨he,tendsto_const_nhds.congr' (.of_forall fun k => (he k).2.symm)⟩

end Unified.Theory09
