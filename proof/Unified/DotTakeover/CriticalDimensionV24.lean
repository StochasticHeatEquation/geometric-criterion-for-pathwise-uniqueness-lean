import CriticalOriginalV8
import Unified.DotTakeover.V8SeparationAssembly

/-!
A common physical exponent for the L15, L57 and L61 interfaces.
Only the strict separation assertion uses the original detection input.
-/
noncomputable section
open MeasureTheory Set SheTheorem Unified
open scoped NNReal ENNReal Topology
namespace SHEUnified.CriticalDimensionV24
open CriticalGeometry
open Unified.Local17.Physical (FM powerIndex orderedAlpha orderedKernel)

universe w d v
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

variable {α γ η : ℝ}

-- Use the actual origin solution and bounds already supplied. Keep its universe.
theorem return_input (h : BoundaryFive.SomeReturn.{w} α γ η) :
    V8Critical.ReturnExponent.{w} α γ η := by
  obtain ⟨S,m,P,p,F,r,c,X,u,sol,A,B,t,hA,hB,hp,hu,bd⟩ := h
  rcases sol with ⟨W,rfl,sw⟩ | ⟨a,N,rfl,sn⟩
  · exact ⟨S,m,P,p,F,r,c,.white W,X,u,sw,A,B,t,hA,hB,hp,hu,
      fun b hb => bd b hb.1 hb.2⟩
  · exact ⟨S,m,P,p,F,r,c,.marked N,X,u,sn,A,B,t,hA,hB,hp,hu,
      fun b hb => bd b hb.1 hb.2⟩

/-- Choose the exponent once, exactly as in L57. Keep the rest of that
same V62 tuple, including the eigenfunction and its single extension.
The L15 spectrum and the integrated estimate use the very same witness. -/
theorem fixed_data (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1) :
    let K := orderedKernel.{0} i hg
    let k := powerIndex (orderedAlpha i) γ
    let ρ := V8Critical.actualRho i γ hg
    ∃ (Φ : FM → ℝ) (G : Measure ℝ → ℝ),
      Group12.PaperWitness.{0} (orderedAlpha i) γ K ρ Φ G ∧
      SpectralV11.EverySolution.{0} K (orderedAlpha i) γ ∧
      SpectralV11.Bounds K k ρ Φ G ∧ SpectralV11.IndicatorAccess.{0} K k ∧
      L14Increment.rigidData.{0} i hg ρ Φ ∧
      (∀ b ∈ Ioo (0:ℝ) 1, ZoomBridge.Literal.PaperSmoothing K k b) ∧
      BoundaryFive.Spectrum K k ρ Φ ∧
      (0 < 1-2*ρ ∧ 1-2*ρ < 1) ∧
      BoundaryFive.ReturnExponent.{w} (orderedAlpha i) γ ρ ∧
      OriginalSeparation.Common.{w} (orderedAlpha i) γ ρ ∧
      V8Critical.Integrated.{w} (orderedAlpha i) γ ρ ∧
      (1 ≤ k + ρ → ∀ μ : FM, μ ≠ 0 → V8Critical.PathwiseUnique.{w} (orderedAlpha i) γ μ) := by
  intro K k ρ
  obtain ⟨Φ,G,p,ev,bounds,acc,rigid,sm⟩ := Classical.choose_spec (SpectralV11.fixed.{0} i hg)
  have law := V8Critical.lift_law.{w} p.1
  have sp := BoundaryFive.spectrum_of_paper p
  obtain ⟨_,_,lo,hi,ret,_⟩ := BoundaryFive.dimension_of_spectrum law sp
  exact ⟨Φ,G,p,ev,bounds,acc,rigid,sm,sp,⟨lo,hi⟩,ret,
    BoundaryFive.literal_dimension law sp,V8Critical.paper_integrated p,V8Critical.paper_critical p⟩

/-- L15's literal existential return and boundary at the canonical exponent.
No detection, start or spectral premise is required. -/
theorem fixed_dimension (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1) :
    let ρ := V8Critical.actualRho i γ hg
    (0 < 1-2*ρ ∧ 1-2*ρ < 1) ∧ OriginalSeparation.Common.{w} (orderedAlpha i) γ ρ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,dim,_,common,_⟩ := fixed_data.{w} i hg
  exact ⟨dim,common⟩

/-- Identify an arbitrary return witness before using the inclusive
critical theorem. Its carrier need not be the carrier of the solutions. -/
theorem identify_return (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (ret : BoundaryFive.SomeReturn.{w} (orderedAlpha i) γ η) :
    η = V8Critical.actualRho i γ hg :=
  (V8Critical.actualRho_iff i hg).mp (return_input ret)

theorem fixed_critical (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (ret : BoundaryFive.SomeReturn.{w} (orderedAlpha i) γ η)
    (ht : 1 ≤ powerIndex (orderedAlpha i) γ + η) :
    ∀ μ : FM, μ ≠ 0 → V8Critical.PathwiseUnique.{v} (orderedAlpha i) γ μ := by
  rw [identify_return i hg ret] at ht
  exact V8Critical.actual_critical i hg ht

/-- Apply L61 directly to the literal L15 inputs at L57's actual exponent.
There is no fresh spectral selection in the strict branch. -/
theorem fixed_separation (det : OriginalSeparation.DetectionV8.{w,d})
    (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (hlt : powerIndex (orderedAlpha i) γ + V8Critical.actualRho i γ hg < 1) :
    ∀ μ : FM, μ ≠ 0 → OriginalSeparation.AtTwo.{v} (orderedAlpha i) γ μ := by
  have ha : 1 < orderedAlpha i ∧ orderedAlpha i ≤ 2 := by
    cases i with
    | none => exact ⟨by change (1:ℝ) < 2; norm_num,le_rfl⟩
    | some a => exact ⟨a.property.1,a.property.2.le⟩
  have common := (fixed_dimension.{w} i hg).2
  have sep : OriginalSeparation.SeparationV8.{w,v} := OriginalSeparation.separation_v8 det
  exact sep _ _ ha.1 ha.2 hg.1 hg.2 _ common.1 common.2.1 common.2.2 hlt

/-- The common dimension and both threshold implications, before choosing
any initial measure. Detection appears only in the strict implication. -/
theorem fixed_split (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1) :
    let ρ := V8Critical.actualRho i γ hg
    let k := powerIndex (orderedAlpha i) γ
    (0 < 1-2*ρ ∧ 1-2*ρ < 1) ∧ OriginalSeparation.Common.{w} (orderedAlpha i) γ ρ ∧
    V8Critical.ReturnExponent.{w} (orderedAlpha i) γ ρ ∧
    V8Critical.BoundaryExponent.{w} (orderedAlpha i) γ ρ ∧
    (1 ≤ k + ρ → ∀ μ : FM, μ ≠ 0 → V8Critical.PathwiseUnique.{v} (orderedAlpha i) γ μ) ∧
    (OriginalSeparation.DetectionV8.{w,d} → k + ρ < 1 →
      ∀ μ : FM, μ ≠ 0 → OriginalSeparation.AtTwo.{v} (orderedAlpha i) γ μ) := by
  obtain ⟨dim,common⟩ := fixed_dimension.{w} i hg
  obtain ⟨_,ret,bd⟩ := V8Critical.actual_exponents.{w,w} i hg
  exact ⟨dim,common,ret,bd,V8Critical.actual_critical i hg,fun det => fixed_separation det i hg⟩

/-- The exact L40 white interfaces. The critical input may present
any return exponent. The dimension output uses the fixed one. -/
theorem white_ports (hg : 1/2 ≤ γ ∧ γ < 1) :
    L40.WhiteExponent.{w} γ (V8Critical.actualRho none γ hg) ∧
    L40.WhiteDimension.{w} γ ∧ L40.WhiteCritical.{w} γ ∧
    (OriginalSeparation.DetectionV8.{w,d} → L40.WhiteSeparation.{w} γ) := by
  have e := OriginalSeparation.white_common.mp (fixed_dimension.{w} none hg).2
  refine ⟨e,fun _ => ⟨_,e⟩,?_,fun det =>
    OriginalSeparation.white_of_separation (OriginalSeparation.separation_v8 det) hg⟩
  intro η ex ht μ hm
  exact V8Critical.to_white
    (fixed_critical none hg (OriginalSeparation.white_common.mpr ex).2.1 ht μ hm)

/-- Both original common-noise formulations of the marked conclusion. -/
theorem marked_both (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (ex : L40.JumpExponent.{w} a γ η) (ht : 1 ≤ powerIndex a.val γ + η) :
    ∀ μ : FM, μ ≠ 0 → Stable.SameNoise.{v} a γ μ true ∧ Stable.SameNoise.{v} a γ μ false :=
  fun μ hm => V8Critical.to_jump a
    (fixed_critical (some a) hg (OriginalSeparation.jump_common.mpr ex).2.1 ht μ hm)

/-- The exact L40 marked interfaces, with the original time-two separation. -/
theorem jump_ports (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1) :
    L40.JumpExponent.{w} a γ (V8Critical.actualRho (some a) γ hg) ∧
    L40.JumpDimension.{w} a γ ∧ L40.JumpCritical.{w} a γ ∧
    (OriginalSeparation.DetectionV8.{w,d} → L40.JumpSeparation.{w} a γ) := by
  have e := OriginalSeparation.jump_common.mp (fixed_dimension.{w} (some a) hg).2
  refine ⟨e,fun _ => ⟨_,e⟩,?_,fun det =>
    OriginalSeparation.jump_of_separation (OriginalSeparation.separation_v8 det) hg⟩
  exact fun _ ex ht μ hm => (marked_both a hg ex ht μ hm).1

end SHEUnified.CriticalDimensionV24
