import Unified.DotTakeover.V8SeparationOriginal

/-!
Both directions of the time-two interface at a nonzero start. The optional
spectral proof follows the order of the V8 argument. The direct separation
theorem remains independent of the existence of a spectral witness.
-/
noncomputable section
open MeasureTheory Set Unified SheTheorem SHEClosed.Joint SHEClosed.Actual.Regularity
open scoped NNReal ENNReal Topology
namespace SHEUnified.OriginalSeparation
open L40
universe w d v z
local notation "FM" => FiniteMeasure ℝ
variable {a : Stable.Index} {γ ρ : ℝ} {μ : FM}

theorem white_at_two_iff (hm : μ ≠ 0) :
    AtTwo.{v} 2 γ μ ↔ Couple.WhiteSeparation.{v} γ μ := by
  refine ⟨?_,white_at_two⟩
  rintro ⟨S,m,P,ip,F,rc,fc,X,Y,u,y,branch,gap⟩
  rcases branch with ⟨_,W,hX,hY⟩ | ⟨j,e,_⟩
  · exact ⟨S,m,P,ip,F,rc,fc,W,X,Y,u,y,(gaussian_iff hm).mpr hX,(gaussian_iff hm).mpr hY,gap⟩
  · exact (j.property.2.ne e.symm).elim

theorem jump_at_two_iff (hm : μ ≠ 0) :
    AtTwo.{v} a.val γ μ ↔ Couple.JumpSeparation.{v} a γ μ := by
  refine ⟨?_,jump_at_two⟩
  rintro ⟨S,m,P,ip,F,rc,fc,X,Y,u,y,branch,gap⟩
  rcases branch with ⟨e,_⟩ | ⟨j,e,N,hX,hY⟩
  · exact (a.property.2.ne e).elim
  · have eq : a = j := Subtype.ext e
    subst j
    exact ⟨S,m,P,ip,F,rc,fc,N,X,Y,u,y,(stable_iff hm).mpr hX,(stable_iff hm).mpr hY,gap⟩

/-- Apply the original spectral implication to actual existence and fixed-time
regularity. Use the resulting spectral exponent in the detection theorem. -/
theorem white_via_spectrum (hg : 1/2 ≤ γ ∧ γ < 1)
    (spectral : WhiteStart.{w} γ → ∃ σ Φ,
      BoundaryFive.Spectrum (Shift.whiteKernel.{z} hg) (scaling 2 γ) σ Φ)
    (det : WhiteDetection.{w,d} γ) (e : WhiteExponent.{w} γ ρ) (hs : scaling 2 γ + ρ < 1) :
    ∀ ν : FM, ν ≠ 0 → Couple.WhiteSeparation.{v} γ ν := by
  obtain ⟨σ,Φ,sp⟩ := spectral (whiteStart hg.1 hg.2)
  have eq : ρ = σ := white_spectrum hg (white_common.mpr e) sp
  have es : WhiteExponent.{w} γ σ := eq ▸ e
  have ss : scaling 2 γ + σ < 1 := eq ▸ hs
  exact fun ν hn => white_pair (det σ es ss ν hn)

theorem jump_via_spectrum (hg : 1/a.val ≤ γ ∧ γ < 1)
    (spectral : JumpStart.{w} a γ → ∃ σ Φ,
      BoundaryFive.Spectrum (Shift.jumpKernel.{z} (b := a) hg) (scaling a.val γ) σ Φ)
    (det : JumpDetection.{w,d} a γ) (e : JumpExponent.{w} a γ ρ)
    (hs : scaling a.val γ + ρ < 1) :
    ∀ ν : FM, ν ≠ 0 → Couple.JumpSeparation.{v} a γ ν := by
  obtain ⟨σ,Φ,sp⟩ := spectral (jumpStart hg.1 hg.2)
  have eq : ρ = σ := jump_spectrum hg (jump_common.mpr e) sp
  have es : JumpExponent.{w} a γ σ := eq ▸ e
  have ss : scaling a.val γ + σ < 1 := eq ▸ hs
  exact fun ν hn => jump_pair (det σ es ss ν hn)

/-- The original uniform separation statement alone supplies both L40 inputs. -/
theorem white_of_separation (sep : SeparationV8.{w,w}) (hg : 1/2 ≤ γ ∧ γ < 1) :
    WhiteSeparation.{w} γ := by
  intro r e hs ν hn
  obtain ⟨hr,ret,bd⟩ := white_common.mpr e
  exact (white_at_two_iff hn).mp
    (sep 2 γ (by norm_num) le_rfl hg.1 hg.2 r hr ret bd hs ν hn)

theorem jump_of_separation (sep : SeparationV8.{w,w})
    (hg : 1/a.val ≤ γ ∧ γ < 1) : JumpSeparation.{w} a γ := by
  intro r e hs ν hn
  obtain ⟨hr,ret,bd⟩ := jump_common.mpr e
  exact (jump_at_two_iff hn).mp
    (sep a.val γ a.property.1 a.property.2.le hg.1 hg.2 r hr ret bd hs ν hn)

end SHEUnified.OriginalSeparation
