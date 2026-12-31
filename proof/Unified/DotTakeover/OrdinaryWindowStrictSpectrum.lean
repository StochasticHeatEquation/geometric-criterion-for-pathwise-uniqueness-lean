import Unified.DotTakeover.OrdinaryWindowOriginalComplete
import L14Increment.ActualGap

/-! Exact original ordinary-window proof with the independently verified
strict spectrum from L14Increment. The same PaperWitness, kernel and rho
are retained; no subcritical substitution or residual spectral premise. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.OrdinaryWindowActual
open Strong (Fixed)
open ClosedWindow (terminal)
open G23.JointLaw (Joint WhiteData MarkedData WhiteLaw MarkedLaw IsKernel)
open Unified.Local17.Physical (Law actualLaw white_actual_law jump_actual_law)
universe v
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard
set_option maxHeartbeats 1800000

theorem canonical_actual_law_paper {α γ : ℝ} (ha : RootAux.Admissible α γ) :
    actualLaw.{0} (canonicalPowerKernel ha) α γ := by
  by_cases h : α=2
  · subst α
    rw [canonicalPowerKernel,dif_pos rfl]
    exact white_actual_law.{0} ⟨ha.power,ha.sub⟩
  · rw [canonicalPowerKernel,dif_neg h]
    exact jump_actual_law.{0} (a:=⟨α,⟨ha.lower,lt_of_le_of_ne ha.upper h⟩⟩) ⟨ha.power,ha.sub⟩

/-- The spectral upper bound at the ORIGINAL rho of THIS given witness.
Both kernels are proved actual for the same parameters; their equality
is the established original law uniqueness, not a new premise. -/
theorem canonical_spectral_of_paper_witness {α γ ρ : ℝ} {K : Law}
    {H : FM→ℝ} {G : Measure ℝ→ℝ} (ha : RootAux.Admissible α γ)
    (w : SHEUnified.Group12.PaperWitness.{v} α γ K ρ H G) :
    ∃ A : ℝ, 0≤A ∧ SpectralBound (canonicalPowerKernel ha) (SHEClosed.Joint.scaling α γ) ρ A := by
  obtain ⟨actual,_,_,common,_,_,_,_,_⟩ := w
  obtain ⟨_,_,_,_,_,_,_,_,_,upper,_,_,_,_,_⟩ := common
  have eq := SHEUnified.ZoomAccess.actual_same actual (canonical_actual_law_paper ha)
  rw [eq] at upper
  exact upper

/-- Original ordinary-window statement for the Gaussian driver, for all
original admissible sigma, windows and regularizing sequences. -/
def PaperOrdinaryWhite (γ ρ : ℝ) : Prop :=
  ∀ {σ c C : ℝ}, 0<σ → σ<ρ → 2*σ+SHEClosed.Joint.scaling 2 γ/2<1 →
    0<c → c<C →
    let k := SHEClosed.Joint.scaling 2 γ
    ∃ M : ℝ, 0≤M ∧ ∀ bseq : ℕ→Fixed 2,
      Tendsto (fun n => (bseq n).ξ) atTop (𝓝 0) →
      ∃ Q : ℕ→FM→ProbabilityMeasure (Joint WhiteData),
      (∀ n, IsKernel (Q n)) ∧ (∀ n μ, WhiteLaw.{0} (bseq n).regular γ μ (Q n μ)) ∧
      (∀ n μ R, WhiteLaw.{0} (bseq n).regular γ μ R → R=Q n μ) ∧
      ∀ (s : ℝ) (v : ℝ≥0), 0<s → s≤(v:ℝ) → (v:ℝ)≤1/2 →
        limsup (fun n => ⨆ μ : FM, ordinaryRealAverage s k c C (terminal v (Q n μ))) atTop ≤
          M*(s/((v:ℝ)+s))^σ

/-- Original ordinary-window statement for arbitrary exhausting bounded
stable spatial intervals; finite starts and the supremum remain unrestricted. -/
def PaperOrdinaryMarked (δ : Stable.Index) (γ ρ : ℝ) : Prop :=
  ∀ {σ c C : ℝ}, 0<σ → σ<ρ → 2*σ+SHEClosed.Joint.scaling δ.val γ/2<1 →
    0<c → c<C →
    let k := SHEClosed.Joint.scaling δ.val γ
    ∃ M : ℝ, 0≤M ∧ ∀ bseq : ℕ→Fixed δ.val,
      Tendsto (fun n => (bseq n).ξ) atTop (𝓝 0) →
      (∀ l r : ℝ, ∀ᶠ n in atTop, Icc l r ⊆ (bseq n).A) →
      ∃ Q : ℕ→FM→ProbabilityMeasure (Joint MarkedData),
      (∀ n, IsKernel (Q n)) ∧ (∀ n μ, MarkedLaw.{0} (α:=δ) (bseq n).regular γ μ (Q n μ)) ∧
      (∀ n μ R, MarkedLaw.{0} (α:=δ) (bseq n).regular γ μ R → R=Q n μ) ∧
      ∀ (s : ℝ) (v : ℝ≥0), 0<s → s≤(v:ℝ) → (v:ℝ)≤1/2 →
        limsup (fun n => ⨆ μ : FM, ordinaryRealAverage s k c C (terminal v (Q n μ))) atTop ≤
          M*(s/((v:ℝ)+s))^σ

theorem white_ordinary_from_paper_witness {γ ρ : ℝ} {K : Law} {H : FM→ℝ} {G : Measure ℝ→ℝ}
    (ha : RootAux.Admissible 2 γ) (w : SHEUnified.Group12.PaperWitness.{v} 2 γ K ρ H G) :
    PaperOrdinaryWhite γ ρ := by
  obtain ⟨A,hA,upper⟩ := canonical_spectral_of_paper_witness ha w
  intro σ c C hσ hσρ hβ hc hC
  exact white_ordinary_window_original ha hσ hσρ hβ hA hc hC upper

theorem marked_ordinary_from_paper_witness (δ : Stable.Index)
    {γ ρ : ℝ} {K : Law} {H : FM→ℝ} {G : Measure ℝ→ℝ}
    (ha : RootAux.Admissible δ.val γ)
    (w : SHEUnified.Group12.PaperWitness.{v} δ.val γ K ρ H G) :
    PaperOrdinaryMarked δ γ ρ := by
  obtain ⟨A,hA,upper⟩ := canonical_spectral_of_paper_witness ha w
  intro σ c C hσ hσρ hβ hc hC
  exact marked_ordinary_window_original δ ha hσ hσρ hβ hA hc hC upper

/-- No remaining spectral premise. The original spectral witness and
the original ordinary-window proposition are proved simultaneously,
with that exact same rho, from the original Gaussian parameters. -/
theorem white_ordinary_strict_spectrum {γ : ℝ} (ha : RootAux.Admissible 2 γ) :
    ∃ (K : Law) (ρ : ℝ) (H : FM→ℝ) (G : Measure ℝ→ℝ),
      SHEUnified.Group12.PaperWitness.{v} 2 γ K ρ H G ∧ PaperOrdinaryWhite γ ρ := by
  obtain ⟨K,ρ,H,G,w,_⟩ :=
    SHEUnified.L14Increment.strict_spectrum.{v} ⟨ha.lower,ha.upper⟩ ⟨ha.power,ha.sub⟩
  exact ⟨K,ρ,H,G,w,white_ordinary_from_paper_witness ha w⟩

/-- The strict stable original branch; again the identical strict
spectral witness is kept, and no extra premise remains. -/
theorem marked_ordinary_strict_spectrum (δ : Stable.Index) {γ : ℝ}
    (ha : RootAux.Admissible δ.val γ) :
    ∃ (K : Law) (ρ : ℝ) (H : FM→ℝ) (G : Measure ℝ→ℝ),
      SHEUnified.Group12.PaperWitness.{v} δ.val γ K ρ H G ∧ PaperOrdinaryMarked δ γ ρ := by
  obtain ⟨K,ρ,H,G,w,_⟩ :=
    SHEUnified.L14Increment.strict_spectrum.{v} ⟨ha.lower,ha.upper⟩ ⟨ha.power,ha.sub⟩
  exact ⟨K,ρ,H,G,w,marked_ordinary_from_paper_witness δ ha w⟩

end Unified.DotTakeover.OrdinaryWindowActual
#print axioms Unified.DotTakeover.OrdinaryWindowActual.canonical_actual_law_paper
#print axioms Unified.DotTakeover.OrdinaryWindowActual.canonical_spectral_of_paper_witness
#print axioms Unified.DotTakeover.OrdinaryWindowActual.white_ordinary_from_paper_witness
#print axioms Unified.DotTakeover.OrdinaryWindowActual.marked_ordinary_from_paper_witness
#print axioms Unified.DotTakeover.OrdinaryWindowActual.white_ordinary_strict_spectrum
#print axioms Unified.DotTakeover.OrdinaryWindowActual.marked_ordinary_strict_spectrum

