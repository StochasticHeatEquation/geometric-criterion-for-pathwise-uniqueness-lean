import GaussianSlab

/-! The residual scalarization and finite-mesh obligations are explicit.
This construction does not assume existence or positivity of a continuum
solution, or any convergence of the mesh. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.Local20.DC30
open scoped Unified.Conv
open Unified.Theory12 (frame frame_confined window_pred planeNoise confined)
open Unified.Theory12.DC30 (LinearLocal GridReads lin_moment lin_unstop act_mem linear_grid_limit
  positive_energy_limit)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {ι κ : Type*} [Countable ι] [Countable κ]
    {e : HilbertBasis ι ℝ Hilbert} {W : WhiteNoise P F}
    {σ : Ω → SignedMeasure ℝ} {b U R : Ω → Field} {M : ℝ≥0 → Ω → Hilbert}

def whiteCap := threshold 2 (Tail.gaussConst 1)

/-- Only scalar disintegration of the given Hilbert integral is requested.
This input has no sign or comparison assertion. -/
def ScalarRows (W : WhiteNoise P F) (d : HilbertBasis κ ℝ Conv.Space)
    (b : Ω → Field) (pb : Tail.Pred F (readField b)) : Prop :=
  ∀ (μ : FiniteMeasure ℝ) (X : Ω → Field) (N : ℝ≥0 → Ω → Conv.Space)
    (px : Tail.Pred F (readField X))
    (hf : ∀ᵐ ω ∂P, Tail.clock 2 0 1 (rawDriver (linearInput b X)) ω ≠ ∞),
    Tail.Walsh W d (raw_pred (linear_pred pb px)) hf N →
    Unweighted P (fun _ => Conv.init 1 μ) N X →
    LinearLocal W μ 1 (act whiteCap b) (unitInput X)

/-- One grid mild equation per n on the given W, no limiting statement. -/
def PositiveMeshes (W : WhiteNoise P F) (b : Ω → Field) : Prop :=
  ∀ μ : FiniteMeasure ℝ, ∀ n : ℕ, ∃ X : ℝ × Ω × ℝ → ℝ,
    Measurable X ∧ confined 1 X ∧ MemLp (act whiteCap b * X) 2 (planeNoise P) ∧
    GridReads W μ 1 (n+2) (act whiteCap b) X ∧ (∀ᵐ z ∂planeNoise P, 0 ≤ X z)

variable (d : HilbertBasis κ ℝ Conv.Space)

theorem deterministic_of_mesh (e : HilbertBasis ι ℝ Hilbert)
    {R₀ : ℝ} (hR : 0 ≤ R₀) (hb : Coefficient P whiteCap b) (hs : Supported P R₀ b)
    (pb : Tail.Pred F (readField b)) (rs : ScalarRows W d b pb) (gs : PositiveMeshes W b) :
    DeterministicSign W e b := by
  intro μ X M px ix j hx
  obtain ⟨_,_,hj⟩ := j
  have hB : 0 ≤ whiteCap := (threshold_pos _ _).le
  obtain ⟨N,hN,hU⟩ := walsh_unweighted d hB hR hb hs ix pb px
    (integrable_const (Conv.init 1 μ)) hx hj
  have hl := rs μ X N px _ hN hU
  have p := unit_pred px
  have i := unit_local ix.meas hU.mem
  have c := act_meas whiteCap pb
  have d' := act_le hB b
  have k := lin_moment zero_lt_one c d' p i hl
  have l := lin_unstop zero_lt_one c d' p k hl
  choose Y my cy iy eq sy using gs μ
  have mx := (window_pred 1 p).measurable_zeroExtend
  obtain ⟨i',lt⟩ := linear_grid_limit zero_lt_one c d' mx (frame_confined _ _)
    (act_mem c d' p k) my cy iy l eq
  exact on_slab_positive (positive_energy_limit mx i' sy lt)

theorem white_grid_initial
    (he : ∀ A : Set ℝ, MeasurableSet A → Measurable[F 0] (fun ω => σ ω A))
    (hi : Integrable (fun ω => (σ ω).totalVariation.real univ) P)
    (hb : Coefficient P (threshold 2 (Tail.gaussConst 1)) b)
    (pb : Tail.Pred F (readField b)) 
    (rs : ∀ n, ScalarRows W d (cut n b) (cut_pred n pb))
    (gs : ∀ n, PositiveMeshes W (cut n b))
    (iu : FiniteWeighted P 2 U) (ir : FiniteWeighted P 2 R)
    (pr : Tail.Pred F (readField (forcing b U R)))
    (hu : Mild P (signedStart σ) M U)
    (j : Tail.Walsh W e (driver_pred pr)
      (forcing_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb iu ir) M) :
    ∃ (V : Ω → Field) (Z : ℝ≥0 → Ω → Hilbert) (pv : Tail.Pred F (readField V))
      (iv : FiniteWeighted P 2 V),
      Tail.Walsh W e (driver_pred (linear_pred pb pv))
        (linear_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb iv) Z ∧
      Mild P (signedStart σ) Z V ∧
      Estimates P F σ U V R 2 (errorCost (Tail.gaussConst 1)) := by
  refine white_local (variation_read (m := F 0) he) he hi hb pb ?_ iu ir pr hu j
  intro n
  have h := cut_coeff n (threshold_pos _ _).le hb
  exact deterministic_of_mesh d e (Nat.cast_nonneg n) h.1 h.2 (cut_pred n pb) (rs n) (gs n)

end Unified.Local20.DC30
end
#check Unified.Local20.DC30.deterministic_of_mesh
#print axioms Unified.Local20.DC30.deterministic_of_mesh
#check Unified.Local20.DC30.white_grid_initial
#print axioms Unified.Local20.DC30.white_grid_initial
