import Unified.Local20.BandPositive
import Unified.Local20.Unique
import Unified.TailCountable

/-! Stable same-noise comparison with both compact positivity obligations
discharged. The raw basis is chosen internally. The forced field is given. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20
open scoped Unified.Conv

variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {ι : Type*} [Countable ι]
    {σ : Ω → SignedMeasure ℝ} {b U R : Ω → Field}
    {M : ℝ≥0 → Ω → Hilbert}

variable {ξ : Ω → FiniteMeasure ℝ}

theorem jump_construct_positive (e : HilbertBasis ι ℝ Hilbert)
    (D : Stable.MarkedPRM a P F)
    (hξ : Measurable[F 0] ξ) (iξ : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (hb : Coefficient P (threshold a.val (stableCost a)) b) (pb : Tail.Pred F (readField b)) :
    ∃ X N, Tail.Pred F (readField X) ∧ FiniteWeighted P 2 X ∧
      Tail.Jump e D (driver (linearInput b X)) 0 1 univ N ∧ Mild P (start ξ) N X ∧ Positive P X := by
  obtain ⟨s,hs,⟨d⟩⟩ := Tail.basis_exists Conv.Space
  let : Countable s := hs.to_subtype
  exact jump_positive_of_compact e hξ iξ hb pb (Band.compact_positive e D d hξ iξ hb pb)

theorem jump_given_positive {e : HilbertBasis ι ℝ Hilbert} {D : Stable.MarkedPRM a P F}
    (hξ : Measurable[F 0] ξ) (iξ : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (hb : Coefficient P (threshold a.val (stableCost a)) b) (pb : Tail.Pred F (readField b))
    (pu : Tail.Pred F (readField U)) (iu : FiniteWeighted P 2 U)
    (hu : Mild P (start ξ) M U)
    (j : Tail.Jump e D (driver (linearInput b U)) 0 1 univ M) : Positive P U := by
  obtain ⟨X,N,p,hx,k,hv,h⟩ := jump_construct_positive e D hξ iξ hb pb
  filter_upwards [jump_unique hb pb pu p iu hx hu hv j k,h] with ω hw hy
  filter_upwards [hw,hy] with y he h' using he.symm ▸ h'

theorem jump_signed_witness_prm {e : HilbertBasis ι ℝ Hilbert}
    {D : Stable.MarkedPRM a P F}
    (hG : G ≤ F 0) (ht : Measurable[F 0] (fun ω => (σ ω).totalVariation))
    (he : ∀ A : Set ℝ, MeasurableSet A → Measurable[F 0] (fun ω => σ ω A))
    (hi : Integrable (fun ω => (σ ω).totalVariation.real univ) P)
    (hb : Coefficient P (threshold a.val (stableCost a)) b) (pb : Tail.Pred F (readField b))
    (pu : Tail.Pred F (readField U)) (iu : FiniteWeighted P 2 U)
    (ir : FiniteWeighted P a.val R) (pr : Tail.Pred F (readField (forcing b U R)))
    (hu : Mild P (start (posStart ∘ σ) - start (negStart ∘ σ)) M U)
    (j : Tail.Jump e D (driver (forcing b U R)) 0 1 univ M) :
    witness G (F 0) P U (variationHeat σ)
      (residualClock a.val R) a.val (errorCost (stableCost a)) := by
  obtain ⟨hξ,hη⟩ := jordan_meas ht he
  obtain ⟨iξ,iη⟩ := jordan_mass hi (fun A hA => (he A hA).mono (F.le 0) le_rfl)
  obtain ⟨s,hs,⟨d⟩⟩ := Tail.basis_exists Conv.Space
  let : Countable s := hs.to_subtype
  exact jump_signed_witness hG ht he hi hb pb pu iu ir pr hu j
    (Band.compact_positive e D d hξ iξ hb pb) (Band.compact_positive e D d hη iη hb pb)

variable {κ : Type*} [Countable κ] {L : ℝ≥0 → Ω → Conv.Space} {R₀ : ℝ}

/-- For an arbitrary spatially supported multiplier, construct a raw
solution and identify every given solution in the same unweighted class.
The identification is for fields modulo the physical slab. -/
theorem jump_compact_solution (d : HilbertBasis κ ℝ Conv.Space)
    (D : Stable.MarkedPRM a P F)
    (hξ : Measurable[F 0] ξ) (iξ : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (hb : Coefficient P (threshold a.val (stableCost a)) b) (pb : Tail.Pred F (readField b))
    (hR : 0 ≤ R₀) (hs : Supported P R₀ b) :
    ∃ X N, Tail.Pred F (readField X) ∧
      Tail.Jump d D (rawDriver (linearInput b X)) 0 1 univ N ∧
      Unweighted P (fun ω => Conv.init 1 (ξ ω)) N X ∧ Positive P X ∧
      ∀ Y, Tail.Pred F (readField Y) → ∀ Z,
        Tail.Jump d D (rawDriver (linearInput b Y)) 0 1 univ Z →
        Unweighted P (fun ω => Conv.init 1 (ξ ω)) Z Y →
        ∀ᵐ ω ∂P, Y ω =ᵐ[slab] X ω := by
  obtain ⟨s,h,⟨e⟩⟩ := Tail.basis_exists Hilbert
  let : Countable s := h.to_subtype
  obtain ⟨X,M,p,hx,j,u,hpos⟩ := jump_construct_positive e D hξ iξ hb pb
  have hi := init_integrable (hξ.mono (F.le 0) le_rfl) iξ
  obtain ⟨N,k,v⟩ := jump_unweighted d (threshold_pos _ _).le hR hb hs hx pb p hi u j
  refine ⟨X,N,p,k,v,hpos,?_⟩
  intro Y q Z l w
  obtain ⟨V,H,pv,hv,jv,uv,he⟩ := Band.reweight e MeasurableSet.univ hb pb hR hs hi q l w
  filter_upwards [jump_unique hb pb pv p hv hx uv u jv j] with ω hw
  exact (he ω).symm.trans hw

theorem jump_raw_positive {d : HilbertBasis κ ℝ Conv.Space} {D : Stable.MarkedPRM a P F}
    (hξ : Measurable[F 0] ξ) (iξ : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (hb : Coefficient P (threshold a.val (stableCost a)) b) (pb : Tail.Pred F (readField b))
    (hR : 0 ≤ R₀) (hs : Supported P R₀ b)
    (pu : Tail.Pred F (readField U))
    (j : Tail.Jump d D (rawDriver (linearInput b U)) 0 1 univ L)
    (hu : Unweighted P (fun ω => Conv.init 1 (ξ ω)) L U) : Positive P U := by
  obtain ⟨X,_,_,_,_,hpos,h⟩ := jump_compact_solution d D hξ iξ hb pb hR hs
  filter_upwards [h U pu L j hu,hpos] with ω hw hy
  filter_upwards [hw,hy] with y he h' using he.symm ▸ h'

end Unified.Local20

#check Unified.Local20.jump_compact_solution
#check Unified.Local20.jump_raw_positive
#print axioms Unified.Local20.jump_compact_solution
#print axioms Unified.Local20.jump_raw_positive

#check Unified.Local20.jump_construct_positive
#check Unified.Local20.jump_given_positive
#check Unified.Local20.jump_signed_witness_prm
#print axioms Unified.Local20.jump_construct_positive
#print axioms Unified.Local20.jump_given_positive
#print axioms Unified.Local20.jump_signed_witness_prm
