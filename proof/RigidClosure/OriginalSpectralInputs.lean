import RigidClosure.FromOriginalSpectrum
import RigidClosure.LevelExtension

noncomputable section
open MeasureTheory Filter Set SheTheorem
open scoped ENNReal NNReal Topology CompactlySupported
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical
open Theory06.Vague (density positiveL1loc localL1 realVague valueY withinY transform)
universe v
attribute [local instance] Pair.m Pair.pr Pair.rc Pair.ic
variable {i : Option Stable.Index} {γ L k ρ t s : ℝ} {Φ : FM → ℝ}
    {G : Measure ℝ → ℝ} {K : Law}

/-- A single arbitrary extension may be used at every level, even
when it is not definitionally the particular chart realization. -/
theorem absorbed_for_any_extension (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (e : Spectral K k ρ Φ) (ext : Extends Φ G) (ht : t ∈ Ioo (0:ℝ) 1) :
    fixedControlOnLevels.{v} i γ L (powerIndex (orderedAlpha i) γ) t Φ G :=
  (absorbed_fixed_actual (L := L) hg ext.levels.charts e.meas e.weight ht).change_extension
    hg.2 (ext.levels.extend e) ext

theorem rigid_of_actual_levels (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (hr : ρ ∈ Ioo (0:ℝ) (1/2)) (hm : Measurable Φ)
    (hw : ∀ μ, 0 ≤ Φ μ ∧ Φ μ ≤ wide μ) (hb : positiveBoxes Φ)
    (he : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ (orderedKernel.{v} i hg) focus
      (powerIndex (orderedAlpha i) γ) b Φ μ = b ^ ρ * Φ μ)
    (loc : levelExtensions Φ) (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1) :
    (∀ w : Pair.{v} i γ L, 0 ≤ D Φ (powerIndex (orderedAlpha i) γ) ρ t w) ∧
    ∀ w : ℕ → Pair.{v} i γ L,
      Tendsto (fun n => D Φ (powerIndex (orderedAlpha i) γ) ρ t (w n)) atTop (𝓝 0) →
      ∀ I : Set ℝ, IsCompact I → Tendsto (fun n =>
        ∫ a, ∫ r in Ioo (0:ℝ) t, ∫ y in I,
          min 1 (|((w n).u r.toNNReal a y : ℝ) - ((w n).v r.toNNReal a y : ℝ)| ^ γ)
          ∂volume ∂volume ∂(w n).P) atTop (𝓝 0) :=
  rigid_of_spectral_chart hg (spectral_of_actual_witness hr hm hw hb he) loc.charts hl ht

/-- Hypotheses used from the spectral proposition, stated for the
same normalized eigenfunction. The local extensions at different
levels need not be supplied compatibly. All other inputs are proved. -/
theorem rigid_of_original_spectrum (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (hr : ρ ∈ Ioo (0:ℝ) (1/2)) (hm : Measurable Φ) (h0 : Φ 0 = 0)
    (hn : ∀ μ, 0 ≤ Φ μ)
    (unit : IsLUB (range fun μ : Local17.Physical.State => Φ μ.val / wide μ.val) 1)
    (lo : ∀ y : ℝ, 0 < y → (∃ μ, inBox y μ) →
      ∃ a : ℝ, 0 < a ∧ ∀ μ, inBox y μ → a ≤ Φ μ)
    (eig : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ (orderedKernel.{v} i hg) focus
      (powerIndex (orderedAlpha i) γ) b Φ μ = b ^ ρ * Φ μ)
    (loc : ∀ L : ℝ, 0 < L → ∃ g : Measure ℝ → ℝ,
      (∀ μ : FM, moment μ 128 ≤ L → g μ = Φ μ) ∧
      ∀ (q : ℕ → Measure ℝ) (μ : Measure ℝ),
        (∀ n, IsLocallyFiniteMeasure (q n)) → IsLocallyFiniteMeasure μ →
        (∀ n, withinY (q n) L) → withinY μ L → realVague q μ →
        Tendsto (fun n => g (q n)) atTop (𝓝 (g μ)))
    (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1) :
    (∀ w : Pair.{v} i γ L, 0 ≤ D Φ (powerIndex (orderedAlpha i) γ) ρ t w) ∧
    ∀ w : ℕ → Pair.{v} i γ L,
      Tendsto (fun n => D Φ (powerIndex (orderedAlpha i) γ) ρ t (w n)) atTop (𝓝 0) →
      ∀ I : Set ℝ, IsCompact I → Tendsto (fun n =>
        ∫ a, ∫ r in Ioo (0:ℝ) t, ∫ y in I,
          min 1 (|((w n).u r.toNNReal a y : ℝ) - ((w n).v r.toNNReal a y : ℝ)| ^ γ)
          ∂volume ∂volume ∂(w n).P) atTop (𝓝 0) := by
  have levels' : levelExtensions Φ := loc
  exact rigid_of_spectral_chart hg (spectral_of_normalization hr hm h0 hn unit lo eig)
    levels'.charts hl ht

/-- The diagonal is obtained for the very same spectral witness as
in the original deficit. No terminal spectral input remains. -/
theorem rigid_by_actual_diagonal (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (e : Spectral (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) ρ Φ)
    (loc : levelExtensions Φ) (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1) :
    (∀ w : Pair.{v} i γ L, 0 ≤ D Φ (powerIndex (orderedAlpha i) γ) ρ t w) ∧
    ∀ w : ℕ → Pair.{v} i γ L,
      Tendsto (fun n => D Φ (powerIndex (orderedAlpha i) γ) ρ t (w n)) atTop (𝓝 0) →
      ∀ I : Set ℝ, IsCompact I → Tendsto (fun n =>
        ∫ a, ∫ r in Ioo (0:ℝ) t, ∫ y in I,
          min 1 (|((w n).u r.toNNReal a y : ℝ) - ((w n).v r.toNNReal a y : ℝ)| ^ γ)
          ∂volume ∂volume ∂(w n).P) atTop (𝓝 0) := by
  refine ⟨D_nonneg hg e hl ht,?_⟩
  intro p hd I hi
  exact rigid_slice_discrepancy hg ht hi p
    (rigid_diagonal_from_spectrum hg e loc.charts hl ht p hd)

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.absorbed_for_any_extension
#print axioms Unified.JointTransport.Rigidity.absorbed_for_any_extension
#check @Unified.JointTransport.Rigidity.rigid_of_actual_levels
#print axioms Unified.JointTransport.Rigidity.rigid_of_actual_levels
#check @Unified.JointTransport.Rigidity.rigid_of_original_spectrum
#print axioms Unified.JointTransport.Rigidity.rigid_of_original_spectrum
#check @Unified.JointTransport.Rigidity.rigid_by_actual_diagonal
#print axioms Unified.JointTransport.Rigidity.rigid_by_actual_diagonal
