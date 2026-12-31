import DotBias6.QCenter
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Stable.Laplace Unified.Local16 Unified.Tail Unified.BridgeScale
open scoped NNReal ENNReal RealInnerProductSpace Classical
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {a : Index}
  {P Q : Measure Ω} {R : Ω → ℝ≥0 → ℝ → ℝ} {r v T : ℝ≥0}
  {G : Set Ω} {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ} {l : ℝ}
  {A B : ℝ≥0∞}


def totalAbs (N : Measure Point) (g : Point → ℝ) :=
  ∫⁻ p, ENNReal.ofReal |g p| ∂N

theorem totalAbs_bound (h : SimpleWindow a F g) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ ω, totalAbs (intensity a) (fun p => g (ω,p)) ≤ C := by
  obtain ⟨B,hB⟩ := h.bounded
  obtain ⟨W,hW⟩ := h.support
  refine ⟨ENNReal.ofReal B * intensity a W.carrier,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top W.finite,fun ω => ?_⟩
  rw [← setLIntegral_const,← lintegral_indicator W.measurable]
  apply lintegral_mono
  intro p
  by_cases hp : p ∈ W.carrier
  · rw [indicator_of_mem hp]
    exact ENNReal.ofReal_le_ofReal (by simpa using hB (ω,p))
  · simp [hW (ω,p) hp]

theorem totalAbs_fin [IsProbabilityMeasure Q] (h : SimpleWindow a F g) :
    (∫⁻ ω, totalAbs (intensity a) (fun p => g (ω,p)) ∂Q) ≠ ∞ := by
  obtain ⟨B,hB,hw⟩ := totalAbs_bound h
  exact ne_top_of_le_ne_top (b := B) hB ((lintegral_mono
    (g := fun _ => B) hw).trans_eq (by simp))

theorem totalAbs_past {N : Measure Point} {f : Point → ℝ} (hf : Integrable f N) (t : ℝ≥0) :
    ENNReal.ofReal |pastRaw N f t| ≤ totalAbs N f := by
  rw [totalAbs,← ofReal_integral_eq_lintegral_ofReal hf.abs
    (ae_of_all _ fun p => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs.trans
    (setIntegral_le_integral hf.abs (ae_of_all _ fun _ => abs_nonneg _)))

theorem int_mu (h : SimpleWindow a F g) (ω : Ω) :
    Integrable (fun p => g (ω,p)) (intensity a) := by
  obtain ⟨B,hB⟩ := h.bounded
  obtain ⟨W,hW⟩ := h.support
  exact MarkedPRM.finite_section W h.pred hB hW ω W.finite

variable [IsProbabilityMeasure P] {D : MarkedPRM a P F}

theorem int_N (hac : Q ≪ P) (D : MarkedPRM a P F) (h : SimpleWindow a F g) :
    ∀ᵐ ω ∂Q, Integrable (fun p => g (ω,p)) (D.N ω) := by
  obtain ⟨B,hB⟩ := h.bounded
  obtain ⟨W,hW⟩ := h.support
  filter_upwards [hac.ae_le (MarkedPRM.CountProof.N_fin D W)] with ω hw
  exact MarkedPRM.finite_section W h.pred hB hW ω hw

structure QWindow (a : Index) (F : Filtration ℝ≥0 m) (R : Ω → ℝ≥0 → ℝ → ℝ)
    (v : ℝ≥0) (g : Ω × Point → ℝ) : Prop where
  orig : SimpleWindow a F g
  tilt : SimpleWindow a F (weighted R g)
  stop : ∀ z, v < z.2.1 → g z = 0
  start : ∀ z, z.2.1 ≤ 0 → g z = 0

theorem cen_cad (hac : Q ≪ P) (D : MarkedPRM a P F) (w : QWindow a F R v g) :
    ∀ᵐ ω ∂Q, IsCadlag (fun t => cen D R g t ω) := by
  filter_upwards [int_N hac D w.orig] with ω hf
  exact (cadlag_cumulative hf).sub (cadlag_cumulative (int_mu w.tilt ω))

#print axioms cen_cad
#print axioms totalAbs_bound
#print axioms totalAbs_fin
#print axioms totalAbs_past
end DotBias6
