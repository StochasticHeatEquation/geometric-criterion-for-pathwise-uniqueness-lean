import SHEUnified.R4.BandPassage

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Theory12
open scoped NNReal ENNReal
namespace SHEUnified.R4

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {S : Finset ℤ} {W : S → ℝ≥0 → Ω → ℝ} {l : ℝ}
  {e : S → ℝ} {b : ℝ → ℝ} {h : S → ℝ≥0 → ℝ} {L : ℝ≥0}
  {U V : ℝ≥0 → Ω → S → ℝ}

/-- The Brownian coefficient on a cell of length l. -/
def cellNoise (l : ℝ) (e : S → ℝ) (b : ℝ → ℝ) (U : ℝ≥0 → Ω → S → ℝ)
    (i : S) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.sqrt (2/l) * e i * b (U t ω i)

/-- Subtract the initial value, the zero-exterior nearest-neighbor drift
and the deterministic shift. No extra process has to be specified. -/
def cellResidual (l : ℝ) (e : S → ℝ) (b : ℝ → ℝ) (h : S → ℝ≥0 → ℝ)
    (U : ℝ≥0 → Ω → S → ℝ) (t : ℝ≥0) (ω : Ω) (i : S) : ℝ :=
  U t ω i - U 0 ω i - (∫ s in (0:ℝ)..t, heatDrift l (fun r => U r ω) i s) -
    pushPath h e b (fun r => U r ω) t i

/-- A continuous adapted solution. At each fixed t its residual is the
probability limit of the usual Brownian left sums, with the last interval
ending at t. There is no simultaneous exceptional-set premise on the SDE. -/
structure GaussianGridSolution (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (W : S → ℝ≥0 → Ω → ℝ) (l : ℝ) (e : S → ℝ) (b : ℝ → ℝ)
    (h : S → ℝ≥0 → ℝ) (U : ℝ≥0 → Ω → S → ℝ) : Prop where
  adapted : ∀ i, Adapted F (fun t ω => U t ω i)
  cont : ∀ᵐ ω ∂P, ∀ i, Continuous (fun t => U t ω i)
  equation : ∀ i, IsBrownianIntegral P (W i) (cellNoise l e b U i)
    (fun t ω => cellResidual l e b h U t ω i)

omit m in
theorem residual_path (l : ℝ) (e : S → ℝ) (b : ℝ → ℝ) (h : S → ℝ≥0 → ℝ)
    (U : ℝ≥0 → Ω → S → ℝ) (ω : Ω) (T : ℝ≥0) :
    HeatPath l T (U 0 ω) (fun t => U t ω) (fun t => cellResidual l e b h U t ω)
      (pushPath h e b (fun t => U t ω)) := by
  intro t _ i
  unfold cellResidual
  ring

omit m in
theorem cellNoise_lip (hL : LipschitzWith L b) (l : ℝ) (e : S → ℝ)
    (U V : ℝ≥0 → Ω → S → ℝ) (i : S) (s : ℝ≥0) (ω : Ω) :
    |cellNoise l e b U i s ω - cellNoise l e b V i s ω| ≤
      (|Real.sqrt (2/l) * e i| * (L:ℝ)) * |U s ω i - V s ω i| := by
  rw [cellNoise,cellNoise,← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [Real.dist_eq] using hL.dist_le_mul (U s ω i) (V s ω i)) (abs_nonneg _)

theorem cell_quiet (hw : ∀ i, CellBrownian P F (W i)) (hL : LipschitzWith L b)
    (hu : GaussianGridSolution P F W l e b 0 U)
    (hv : GaussianGridSolution P F W l e b h V) (T : ℝ≥0) (i : S) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, quietBand T (fun s => U s ω i - V s ω i)
      (fun s => cellResidual l e b 0 U s ω i) (fun s => cellResidual l e b h V s ω i)
      (bandIndex k) := by
  refine brownian_quiet (hw i) (D := fun s ω => U s ω i - V s ω i)
    (fun s => (hu.adapted i s).sub (hv.adapted i s)) ?_ ?_ ?_ ?_
    (hu.equation i) (hv.equation i) ?_ (cellNoise_lip hL l e U V i) T
  · exact fun s => measurable_const.mul (hL.continuous.measurable.comp (hu.adapted i s))
  · exact fun s => measurable_const.mul (hL.continuous.measurable.comp (hv.adapted i s))
  · exact hu.cont.mono fun ω hw => continuous_const.mul (hL.continuous.comp (hw i))
  · exact hv.cont.mono fun ω hw => continuous_const.mul (hL.continuous.comp (hw i))
  · exact mul_nonneg (abs_nonneg _) L.coe_nonneg

/-- Sitewise comparison only requires a common filtered Brownian driver
at each coordinate. No relation between different coordinates is used. -/
theorem common_cell_order (hw : ∀ i, CellBrownian P F (W i))
    (hl : 0 < l) (he : ∀ i, 0 ≤ e i) (hb : ∀ x, 0 ≤ b x) (hL : LipschitzWith L b)
    (hh : ∀ i t, 0 ≤ h i t) (hm : ∀ i, Measurable (h i)) (hd : ∀ i, ∃ C, ∀ t, h i t ≤ C)
    (hu : GaussianGridSolution P F W l e b 0 U)
    (hv : GaussianGridSolution P F W l e b h V)
    (hz : ∀ᵐ ω ∂P, ∀ i, U 0 ω i ≤ V 0 ω i) :
    ∀ᵐ ω ∂P, ∀ t i, U t ω i ≤ V t ω i := by
  have bounded (T : ℝ≥0) : ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, U t ω i ≤ V t ω i := by
    filter_upwards [hu.cont,hv.cont,hz,ae_all_iff.mpr (cell_quiet hw hL hu hv T)]
      with ω cu cv init quiet
    have lower := residual_path l e b 0 U ω T
    have noPush : pushPath (0 : S → ℝ≥0 → ℝ) e b (fun r => U r ω) = 0 := by
      ext t i
      simp [pushPath,pushTerm]
    rw [noPush] at lower
    exact grid_path_order hl he hb hL.continuous hh hm hd cu cv lower
      (residual_path l e b h V ω T) init quiet
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => bounded n)] with ω hω
  intro t
  obtain ⟨n,hn⟩ := exists_nat_ge t
  exact hω n t hn

/-- Order for the finite lattice with zero exterior and a positive
deterministic shift in the upper equation. The independence between cells
is recorded as in the statement and is unnecessary for comparison itself. -/
theorem lattice_gaussian_shift_order
    (hw : ∀ i, IsBrownianReal (W i) P) (ha : ∀ i, Adapted F (W i))
    (hf : ∀ i s t, s ≤ t → Indep (F s) (MeasurableSpace.comap (W i t - W i s) inferInstance) P)
    (_hi : iIndepFun (fun i ω t => W i t ω) P)
    (hl : 0 < l) (he : ∀ i, e i = 0 ∨ e i = 1)
    (hb : ∀ x, 0 ≤ b x) (hL : LipschitzWith L b)
    (hh : ∀ i t, 0 ≤ h i t) (hm : ∀ i, Measurable (h i)) (hd : ∀ i, ∃ C, ∀ t, h i t ≤ C)
    (hu : GaussianGridSolution P F W l e b 0 U)
    (hv : GaussianGridSolution P F W l e b h V)
    (hz : ∀ᵐ ω ∂P, ∀ i, U 0 ω i ≤ V 0 ω i) :
    ∀ᵐ ω ∂P, ∀ t i, U t ω i ≤ V t ω i := by
  refine common_cell_order (fun i => ⟨hw i,ha i,hf i⟩) hl ?_ hb hL hh hm hd hu hv hz
  intro i
  rcases he i with h0|h1
  · exact h0.ge
  · rw [h1]
    exact zero_le_one

end SHEUnified.R4
