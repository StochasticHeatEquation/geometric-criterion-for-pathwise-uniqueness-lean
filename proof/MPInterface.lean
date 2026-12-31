import MPStop
import MPDensity
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology AnyRank.Stability
namespace AnyRank.MP
open OrderChain.Rank (H)
open Refinement Coordinate
set_option maxHeartbeats 500000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {R : Profile} {s t a b u : ℝ≥0} {i j : Fin R.width}


open Unified.Group16Stop
variable {σ : Ω → ℝ≥0} {W : Driver P F R}
  {c d : Fin R.width → Time P} {v w : Ω → H}


open Unified Unified.Conv Unified.Theory10 Unified.LinearInputs16 Unified.LinearInputs16.Unique
open Unified.Couple.Lip SheTheorem
open Innovations (integrand)
variable {A : Heat} {Q : Rows A} {hd : KernelDom Q}
  {X : ℝ≥0 → Ω → H} {b' : ScalarField Ω} {τ : Ω → ℝ≥0}

lemma uncap (hd : KernelDom Q) (b' : ScalarField Ω) (X : ℝ≥0 → Ω → H)
    (i : Fin R.width) (σ : Ω → ℝ≥0) {r : ℝ} {ω : Ω}
    (hr : r ∈ Ioc (s:ℝ) (t:ℝ)) (h : r ≤ (σ ω:ℝ)) :
    integrand R hd (stopField (liftTime σ) b') X s t i r ω =
      integrand R hd b' X s t i r ω := by
  have ha : 0 < r.toNNReal ∧ (r.toNNReal : WithTop ℝ≥0) ≤ liftTime σ ω :=
    ⟨Real.toNNReal_pos.mpr (lt_of_le_of_lt s.coe_nonneg hr.1),
      WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr h)⟩
  simp only [Innovations.integrand,stopField,ite_eq_left ha]

theorem stopped_raw (hσ : IsStoppingTime F (liftTime σ))
    (h : Ito R W s t c v) (k : Ito R W s t d w)
    (hc : ∀ i, ∀ᵐ r ∂volume, ⇑(c i r) =ᵐ[P] integrand R hd (stopField (liftTime σ) b') X s t i r)
    (hd' : ∀ i, ∀ᵐ r ∂volume, ⇑(d i r) =ᵐ[P] integrand R hd b' X s t i r) :
    ∀ᵐ ω ∂P, t ≤ σ ω → v ω = w ω := by
  apply stop_eq hσ h k
  intro i
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (hc i),
    ae_restrict_of_ae (hd' i)] with r hr h₁ h₂
  filter_upwards [h₁,h₂] with ω hx hy he
  exact hx.trans ((uncap hd b' X i σ hr he).trans hy.symm)

theorem nested (hσ : IsStoppingTime F (liftTime σ)) (hle : σ ≤ᵐ[P] τ)
    (h : Ito R W s t c v) (k : Ito R W s t d w)
    (hc : ∀ i, ∀ᵐ r ∂volume, ⇑(c i r) =ᵐ[P] integrand R hd (stopField (liftTime σ) b') X s t i r)
    (hd' : ∀ i, ∀ᵐ r ∂volume, ⇑(d i r) =ᵐ[P] integrand R hd (stopField (liftTime τ) b') X s t i r) :
    ∀ᵐ ω ∂P, t ≤ σ ω → v ω = w ω := by
  apply stop_eq hσ h k
  intro i
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (hc i),
    ae_restrict_of_ae (hd' i)] with r hr h₁ h₂
  filter_upwards [h₁,h₂,hle] with ω hx hy hl he
  rw [hx,hy,uncap hd b' X i σ hr he,uncap hd b' X i τ hr (he.trans (NNReal.coe_le_coe.mpr hl))]

#print axioms density
#print axioms stop_eq
#print axioms stopped_raw
#print axioms nested
