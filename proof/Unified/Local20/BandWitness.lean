import Unified.Local20.BandConvergence
import Unified.Local20.SignedWitness

/-! Positive transfer from ordinary finite jump bands to the full
compact equation, including arbitrary predictable representatives. -/
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Band
open Unified.Stable
variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {S : Set Point}
    {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}
    {H : ℝ≥0 → Ω → ℝ → Hilbert} {M : ℝ≥0 → Ω → Hilbert}
open scoped Unified.Conv
variable {κ : Type*} [Countable κ] {d : HilbertBasis κ ℝ Conv.Space}
    {ξ : Ω → FiniteMeasure ℝ} {b X : Ω → Field} {A : Ω → Conv.Space}
    {Z : ℝ≥0 → Ω → Conv.Space} {r : ℝ}

omit [Countable κ] in
theorem reweight (e : HilbertBasis ι ℝ Hilbert) (hS : MeasurableSet S)
    (hb : Coefficient P (threshold a.val (stableCost a)) b) (pb : Tail.Pred F (readField b))
    (hr : 0 ≤ r) (hs : Supported P r b) (hi : Integrable A P)
    (p : Tail.Pred F (readField X)) (j : Tail.Jump d D (rawDriver (linearInput b X)) 0 1 S Z)
    (u : Unweighted P A Z X) :
    ∃ Y M, Tail.Pred F (readField Y) ∧ FiniteWeighted P 2 Y ∧
      Tail.Jump e D (driver (linearInput b Y)) 0 1 S M ∧
      Mild P (fun ω => restrictHeat (A ω)) M Y ∧ (∀ ω, Y ω =ᵐ[slab] X ω) := by
  let Y := fun (ω : Ω) (z : ℝ × ℝ) => readField X z.1.toNNReal ω z.2
  have hY : readField Y = readField X := by
    funext s ω y
    simp [Y,readField]
  have hZ : rawDriver (linearInput b Y) = rawDriver (linearInput b X) := by
    funext s ω y
    simp [rawDriver,linearInput,Y,readField]
  rw [← hZ] at j
  have q : Tail.Pred F (readField Y) := hY.symm ▸ p
  have hy (ω) : Y ω =ᵐ[slab] X ω := by
    filter_upwards [slab_time_ae] with z hz
    simp only [Y,readField,Real.coe_toNNReal _ hz.1,Prod.mk.eta]
  have hm : Measurable (Function.uncurry Y) := p.meas
  have he : ∀ᵐ ω ∂P, restrictHeat ((A + Z 1) ω) =ᵐ[slab] weight • Y ω := by
    filter_upwards [u.mild] with ω hw
    filter_upwards [restrictHeat_ae ((A + Z 1) ω),hw,hy ω] with z hz h1 h2
    exact hz.trans (congrArg (weight z * ·) (h1.trans h2.symm))
  have hx := weighted_of_rep (restrictHeat.integrable_comp (hi.add u.terminal))
    (ae_of_all _ fun ω => hm.comp (measurable_const (a := ω) |>.prodMk measurable_id)) he
  have hB := (threshold_pos a.val (stableCost a)).le
  have hc := compact_clock a.property.1 a.property.2.le hB hr hb hs hx
  have hf := linear_clock_finite a.property.1 a.property.2.le hB hb hx
  obtain ⟨M,l⟩ := Tail.jump_exists e D (driver_pred (linear_pred pb q)) hS hf
  refine ⟨Y,M,q,hx,l,?_,hy⟩
  filter_upwards [he,jump_commute_set hS (linear_pred pb q) hc.1 hf j l] with ω hw h
  rw [Pi.add_apply,map_add,h 1] at hw
  exact hw

/-- Only finite bands, with the same compensation as the retained marks. -/
def FinitePositive (D : MarkedPRM a P F) (d : HilbertBasis κ ℝ Conv.Space)
    (b : Ω → Field) (ξ : Ω → FiniteMeasure ℝ) :=
  ∀ n k X, Tail.Pred F (readField X) → ∀ Z,
    Tail.Jump d D (rawDriver (linearInput (cut n b) X)) 0 1 (band k) Z →
      Unweighted P (fun ω => Conv.init 1 (ξ ω)) Z X → Positive P X

theorem compact (e : HilbertBasis ι ℝ Hilbert)
    (hξ : Measurable[F 0] ξ) (iξ : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (hb : Coefficient P (threshold a.val (stableCost a)) b) (pb : Tail.Pred F (readField b))
    (pos : FinitePositive D d b ξ) : CompactPositive D d b ξ := by
  intro n X p Z j u
  have hB := (threshold_pos a.val (stableCost a)).le
  obtain ⟨hc,hs⟩ := cut_coeff n hB hb
  have pc := cut_pred n pb
  have hi := init_integrable (hξ.mono (F.le 0) le_rfl) iξ
  obtain ⟨Y,M,q,hy,l,v,he⟩ := reweight e MeasurableSet.univ hc pc (Nat.cast_nonneg n) hs hi p j u
  choose U N t hu k w using fun i => construct e D (band_meas i) (start_meas hξ)
    (start_int (hξ.mono (F.le 0) le_rfl) iξ) hc pc
  have hp (i) : Positive P (U i) := by
    obtain ⟨L,z,hl⟩ := jump_unweighted_set d (band_meas i) hB (Nat.cast_nonneg n)
      hc hs (hu i) pc (t i) hi (w i) (k i)
    exact pos n i (U i) (t i) L z hl
  have h := positive_limit q hy hp (fun i => finite_sub_pred q (t i) hy (hu i))
    (convergence hc pc q t hy hu l k v w)
  filter_upwards [h] with ω hω
  filter_upwards [hω,he ω] with z hz hez using hez ▸ hz

theorem signed_witness {σ : Ω → SignedMeasure ℝ} {U R : Ω → Field} {e : HilbertBasis ι ℝ Hilbert}
    {D : Stable.MarkedPRM a P F} {d : HilbertBasis κ ℝ Conv.Space}
    (hG : G ≤ F 0) (ht : Measurable[F 0] (fun ω => (σ ω).totalVariation))
    (he : ∀ A : Set ℝ, MeasurableSet A → Measurable[F 0] (fun ω => σ ω A))
    (hi : Integrable (fun ω => (σ ω).totalVariation.real univ) P)
    (hb : Coefficient P (threshold a.val (stableCost a)) b) (pb : Tail.Pred F (readField b))
    (pu : Tail.Pred F (readField U)) (iu : FiniteWeighted P 2 U)
    (ir : FiniteWeighted P a.val R) (pr : Tail.Pred F (readField (forcing b U R)))
    (hu : Mild P (start (posStart ∘ σ) - start (negStart ∘ σ)) M U)
    (j : Tail.Jump e D (driver (forcing b U R)) 0 1 univ M)
    (posξ : FinitePositive D d b (posStart ∘ σ)) (posη : FinitePositive D d b (negStart ∘ σ)) :
    witness G (F 0) P U (variationHeat σ)
      (residualClock a.val R) a.val (errorCost (stableCost a)) := by
  obtain ⟨hξ,hη⟩ := jordan_meas ht he
  obtain ⟨iξ,iη⟩ := jordan_mass hi (fun A hA => (he A hA).mono (F.le 0) le_rfl)
  exact jump_signed_witness hG ht he hi hb pb pu iu ir pr hu j
    (compact e hξ iξ hb pb posξ) (compact e hη iη hb pb posη)

end Unified.Local20.Band

#check Unified.Local20.Band.signed_witness
#print axioms Unified.Local20.Band.reweight
#print axioms Unified.Local20.Band.compact
#print axioms Unified.Local20.Band.signed_witness
