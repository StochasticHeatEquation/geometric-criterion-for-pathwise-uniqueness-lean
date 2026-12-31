import L43.MixedChain

/-! Killed mass and backward martingales when the dominating whole field
has an arbitrary density, arbitrary finite impulses, or both. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.White43
open Unified Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2 Unified.Theory10.Window
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1400000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {T t : ℝ≥0}
    {O O' : Option (ℝ × ℝ)} {hO : ValidDomain O} {I : ℝ × ℝ}
    {L M : ℝ} {c b u v : ScalarField Ω} {f g : ℝ → ℝ}
    {ξ ν : Ω → FiniteMeasure ℝ} {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    {n j : ℕ} {B : Inserts F n} {B' : Inserts F j}
    {Z : (ℝ → ℝ) → Ω → ℝ} {σ : Ω → ℝ≥0}
variable [F.IsComplete P] [F.IsRightContinuous]
open scoped AnyRank.Stability
open OrderChain.Rank (H)
open AnyRank.Caps (asRow asRow_meas)
open Unified.DotTakeover.L44 (Emission noneInserted duration)
variable {q r : Emission Ω} {a : Ω → ℝ → H} {y : Ω → Plane → ℝ}

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem density_zero : Density F P T (0 : Emission Ω) := by
  refine ⟨measurable_const,fun _ _ _ => measurable_const,?_⟩
  exact ae_of_all _ fun _ => integrable_zero _ _ _

omit [IsProbabilityMeasure P] in
theorem square_zero : SquareSource P T (0 : Emission Ω) :=
  ae_of_all _ fun _ => MemLp.zero

theorem mixed_states.no_density (h : mixed_states W T hO ξ B 0 c u X) :
    states W T hO ξ B c u X := by
  refine ⟨h.1,?_⟩
  intro t ht f hf
  filter_upwards [h.2 t ht f hf] with ω hw
  simpa only [mixed_read,table_read,reading,mix,Pi.add_apply,sourceRead,Pi.zero_apply,
    zero_mul,integral_zero,zero_add] using hw

theorem killed_whole (W : WhiteNoise P F) (hk : ValidDomain (some I))
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (hG : ∀ k, Bridge.GraphRead (Smooth.frame k) W)
    (hC : ∀ k, Bridge.CoordinatePair (Smooth.frame k) P F)
    (hI : ∀ k, Bridge.HeatInputs (Smooth.frame k) P F)
    (hR' : ∀ k, Bridge.PastRows (Smooth.frame k) W)
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν)
    (hxd : ∀ᵐ ω ∂P, ∀ᵐ z ∂(ξ ω).toMeasure, z ∈ spatialDomain (some I))
    (h0 : ∀ᵐ ω ∂P, (ξ ω).toMeasure ≤ (ν ω).toMeasure) (B' : Inserts F j)
    (hr : Density F P T r) (sr : SquareSource P T r)
    (hp : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ r (ω,p)) :
    ∃ u v X Y, evolves W T hk ξ (noneInserted F) 0 c u ∧ evolves W T full_line ν B' r c v ∧
      states W T hk ξ (noneInserted F) c u X ∧ mixed_states W T full_line ν B' r c v Y ∧
      Fields P T (some I) none u v ∧
      (∀ t ≤ T, ∀ᵐ ω ∂P, (X t ω).toMeasure ≤ (Y t ω).toMeasure) ∧
      (Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P 2 T c v →
        Regular45 P F (Calendar45.fixed (openInterval I)) (WhiteRead45 W) T c
          (onD (spatialDomain (some I)) u) ξ X) := by
  have hi : OrderedImpulses P T (noneInserted F) B' := by
    filter_upwards with ω s _ _
    simp only [impulseAt,Finset.univ_eq_empty,Finset.sum_empty,FiniteMeasure.toMeasure_zero]
    exact bot_le
  have hd : Dominates P T 0 r :=
    hp.mono fun _ hw => hw.mono fun _ e => ⟨le_rfl,e⟩
  obtain ⟨u,v,X,Y,hu,hv,hX,hY,ho,hm,_⟩ := coupled W hk full_line (subset_univ _)
    pc hL hc hG hC hI hR' hx hy (B' := B') hxd
    (ae_of_all _ fun _ => ae_of_all _ fun z => mem_univ z) h0
    (fun _ _ => ae_of_all _ fun _ i => Fin.elim0 i)
    (fun _ _ => ae_of_all _ fun _ _ _ => ae_of_all _ fun z => mem_univ z) hi
    density_zero hr square_zero sr (ae_of_all _ fun _ => ae_of_all _ fun _ _ => rfl)
    (ae_of_all _ fun _ => ae_of_all _ fun p h => (h (mem_univ p.2)).elim) hd
  exact ⟨u,v,X,Y,hu,hv,hX.no_density,hY,ho,hm,fixed_white hx hxd hX.no_density pc hL hc hu.1 ho⟩

end Unified.Theory11.White43
#print axioms Unified.Theory11.White43.killed_whole
