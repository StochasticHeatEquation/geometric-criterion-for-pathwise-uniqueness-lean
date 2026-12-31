import STV8Growth

/-! Pass from arbitrary deterministic same-driver ordered pairs to every
representative of the accepted strong kernels. The construction is on
a usual reference space of universe zero, independent of the universe
of both the random-start pair and the return witness. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Theory07.Killing Unified.Local16.Strong Unified SheTheorem Unified.Local16
open SHEClosed.Joint (scaling)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEUnified.Group22.PathReader (leftDensity)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Success.V8
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
set_option maxHeartbeats 1000000
universe v w z

variable {E : Type} [MeasurableSpace E] {α γ ρ c C H : ℝ}

def Realizes (D : Branch E) (α γ : ℝ) : Prop :=
  ∀ (ξ : ℝ) (U : Set ℝ) (L : Measure E) (f : Reader E), D ξ U L f →
    Measurable f ∧ ∃ (b : Fixed α) (S : G23.JointLaw.Space.{0})
      (Z : ClockRoot.Driver S.P S.ℱ α) (N : S.Ω → E),
      b.ξ = ξ ∧ b.A = U ∧ MeasurePreserving N S.P L ∧
      ∀ x : State, let X := track (onInput f x N)
                   SchemePath Z b.scheme γ x X (leftDensity X)

theorem white_realizes (ha : RootAux.Admissible 2 γ) :
    Realizes (whiteMaps γ) 2 γ := by
  rintro ξ U L f ⟨rfl,hξ,K,hK,hf⟩
  let b : Fixed 2 :=
    ⟨ξ,hξ,univ,ordConnected_univ,fun h => (lt_irrefl _ h).elim,fun _ => rfl⟩
  obtain ⟨S,_,W,_,_,hx⟩ := white_source b ha 0
  refine ⟨hf.measurable,b,S,.white W,whiteRecord W,rfl,rfl,
    (white_original (b:=b) hx hf).1,?_⟩
  exact fun x => realize_white W x (b:=b) ha hf

theorem marked_realizes (a : Stable.Index) (ha : RootAux.Admissible a.val γ) :
    Realizes (markMaps a γ) a.val γ := by
  rintro ξ U L f ⟨hξ,hi,hb,K,hK,hf⟩
  let b : Fixed a.val :=
    ⟨ξ,hξ,U,hi,fun _ => hb,fun h => (a.property.2.ne h).elim⟩
  obtain ⟨S,_,D,_,_,hx⟩ := marked_source a b ha 0
  refine ⟨hf.measurable,b,S,.marked D,fullArray D .all,rfl,rfl,
    (marked_original_map (b:=b) hx hf).1,?_⟩
  exact fun x => realize_marked D x (b:=b) ha hf

theorem canonical_growth {D : Branch E} (hr : Realizes D α γ)
    (h : PhysicalGrowth.{0} α γ c C H (1/4)) :
    Growth D c C (scaling α γ) H := by
  obtain ⟨R,hR,hJ⟩ := h
  obtain ⟨η,hη,level⟩ := dyadic_threshold hJ
  refine ⟨R,η,hR,hη,?_⟩
  intro J hj
  obtain ⟨ξ₀,r,hξ₀,_,run⟩ := level J hj
  refine ⟨ξ₀,max r 1,hξ₀,lt_max_of_lt_right zero_lt_one,?_⟩
  intro ξ U _ hξ hU L f hd x y d π₀ hs
  obtain ⟨hf,b,S,Z,N,hb,hu,hn,hx⟩ := hr ξ U L f hd
  have hξ' : b.ξ ≤ ξ₀ := hb.trans_le hξ
  have hU' : Icc (-r) r ⊆ b.A := by
    rw [hu]
    exact (Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _)).trans hU
  have ho := pathwise_order (d:=Z) (b:=b) (hx y) (hx x) (start_order hs)
  have ht := run Z b x y _ _ _ _ d π₀ hξ' hU' (hx x) (hx y)
    (ho.mono fun _ hw t _ => hw t) hs
  exact reader_bias hn hf ht.2

/-- The sole open analytic input is ordered growth, with the original
strict return condition. The change to c/2 handles c = C. -/
theorem of_ordered_growth {D : Branch E} (hr : Realizes D α γ)
    (ha : RootAux.Admissible α γ) (hρ : ReturnExponent.{z} α γ ρ)
    (hstrict : scaling α γ + ρ < 1) (hc : 0 < c) (hC : c ≤ C)
    (hH : scaling α γ + 1/2 < H) (hg : OrderedGrowth.{0,z} α γ ρ) :
    Growth D (c/2) C (scaling α γ) H := by
  exact canonical_growth hr
    (hg ha hρ hstrict (c/2) C H (1/4) (by positivity) (by linarith) hH (by norm_num))

end DS5.Success.V8

