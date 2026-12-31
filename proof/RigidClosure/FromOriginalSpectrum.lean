import RigidClosure.AbsorbedOriginal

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

/-- Abstract the two conclusions with their full slab formula only
after all box and absorption inputs have been supplied. -/
theorem rigid_of_spectral_chart (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (e : Spectral (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) ρ Φ)
    (a : chartData Φ) (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1) :
    (∀ w : Pair.{v} i γ L, 0 ≤ D Φ (powerIndex (orderedAlpha i) γ) ρ t w) ∧
    ∀ w : ℕ → Pair.{v} i γ L,
      Tendsto (fun n => D Φ (powerIndex (orderedAlpha i) γ) ρ t (w n)) atTop (𝓝 0) →
      ∀ I : Set ℝ, IsCompact I → Tendsto (fun n =>
        ∫ a, ∫ r in Ioo (0:ℝ) t, ∫ y in I,
          min 1 (|((w n).u r.toNNReal a y : ℝ) - ((w n).v r.toNNReal a y : ℝ)| ^ γ)
          ∂volume ∂volume ∂(w n).P) atTop (𝓝 0) :=
  rigid_actual_box hg e a hl ht (absorbed_fixed_actual hg a e.meas e.weight ht)

/-- Direct interface to the existing uniform extensions, using their
limit chart for the very same Φ in the deficit. -/
theorem rigid_of_uniform_extensions (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (e : Spectral (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) ρ Φ)
    {u : ℕ → FM → ℝ}
    (hu : Theory06.Vague.uniformExtensions Theory06.Vague.embed u Φ)
    (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1) :
    (∀ w : Pair.{v} i γ L, 0 ≤ D Φ (powerIndex (orderedAlpha i) γ) ρ t w) ∧
    ∀ w : ℕ → Pair.{v} i γ L,
      Tendsto (fun n => D Φ (powerIndex (orderedAlpha i) γ) ρ t (w n)) atTop (𝓝 0) →
      ∀ I : Set ℝ, IsCompact I → Tendsto (fun n =>
        ∫ a, ∫ r in Ioo (0:ℝ) t, ∫ y in I,
          min 1 (|((w n).u r.toNNReal a y : ℝ) - ((w n).v r.toNNReal a y : ℝ)| ^ γ)
          ∂volume ∂volume ∂(w n).P) atTop (𝓝 0) :=
  rigid_of_spectral_chart hg e (Unified.AbsorbedSpectral.chartData_of_uniformExtensions hu) hl ht

theorem rigid_of_actual_uniform (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (hr : ρ ∈ Ioo (0:ℝ) (1/2)) (hm : Measurable Φ)
    (hw : ∀ μ, 0 ≤ Φ μ ∧ Φ μ ≤ wide μ) (hb : positiveBoxes Φ)
    (he : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ (orderedKernel.{v} i hg) focus
      (powerIndex (orderedAlpha i) γ) b Φ μ = b ^ ρ * Φ μ)
    {u : ℕ → FM → ℝ}
    (hu : Theory06.Vague.uniformExtensions Theory06.Vague.embed u Φ)
    (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1) :
    (∀ w : Pair.{v} i γ L, 0 ≤ D Φ (powerIndex (orderedAlpha i) γ) ρ t w) ∧
    ∀ w : ℕ → Pair.{v} i γ L,
      Tendsto (fun n => D Φ (powerIndex (orderedAlpha i) γ) ρ t (w n)) atTop (𝓝 0) →
      ∀ I : Set ℝ, IsCompact I → Tendsto (fun n =>
        ∫ a, ∫ r in Ioo (0:ℝ) t, ∫ y in I,
          min 1 (|((w n).u r.toNNReal a y : ℝ) - ((w n).v r.toNNReal a y : ℝ)| ^ γ)
          ∂volume ∂volume ∂(w n).P) atTop (𝓝 0) :=
  rigid_of_uniform_extensions hg (spectral_of_actual_witness hr hm hw hb he) hu hl ht

/-- No distinguished representatives or common ambient probability
space are required for a sequence of pairs. -/
theorem rigid_diagonal_from_spectrum (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (e : Spectral (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) ρ Φ)
    (a : chartData Φ) (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1)
    (p : ℕ → Pair.{v} i γ L)
    (hd : Tendsto (fun n => D Φ (powerIndex (orderedAlpha i) γ) ρ t (p n)) atTop (𝓝 0)) :
    diagonalSlices (powerIndex (orderedAlpha i) γ) t p :=
  to_diagonalSlices hg e (chartValue_extends e a) hl ht p hd
    (absorbed_input_actual hg e a ht)
    (compactSlices_of_marginals hg ht (fun _ hs => box_marginals_actual i γ hl hs) p)

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.rigid_of_spectral_chart
#print axioms Unified.JointTransport.Rigidity.rigid_of_spectral_chart
#check @Unified.JointTransport.Rigidity.rigid_of_uniform_extensions
#print axioms Unified.JointTransport.Rigidity.rigid_of_uniform_extensions
#check @Unified.JointTransport.Rigidity.rigid_of_actual_uniform
#print axioms Unified.JointTransport.Rigidity.rigid_of_actual_uniform
#check @Unified.JointTransport.Rigidity.rigid_diagonal_from_spectrum
#print axioms Unified.JointTransport.Rigidity.rigid_diagonal_from_spectrum
