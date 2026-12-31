import Unified.Laplace30.ActualAlmost
import Unified.Laplace30.ActualReads
open MeasureTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local17.Physical
open Unified.Local16.Window05 (massPower)
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.ShortTransfer
universe u
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}


open MarkedGrid (LineAlmost MeshAlmost ReadAlmost)
variable {δ : Stable.Index} {N : Stable.MarkedPRM δ P F}
    {b : Strong.Fixed δ.val} {a : RootAux.Admissible δ.val γ}

/-- One physical reference system for one time and coefficient.
Only marked readouts remain. Either fixed-time rows or a.e. rows on
any sufficiently short right-hand interval are enough. -/
def MarkedReference (b : Strong.Fixed δ.val) (a : RootAux.Admissible δ.val γ)
    (T : ℝ≥0) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (_ : F.IsComplete P) (_ : F.IsRightContinuous)
    (D : Stable.MarkedPRM δ P F) (U : State → Paths.Process Ω),
    DualOrder.Physical (.marked D) b γ U ∧
      ((DualOrder.LineTask D b a T U ∧ DualOrder.MeshTask D b a T) ∨
        ∃ H : ℝ≥0, T < H ∧ ReadAlmost D b a T H U)

theorem marked_reference (p : DualOrder.Physical (.marked N) b γ U)
    (l : DualOrder.LineTask N b a T U) (c : DualOrder.MeshTask N b a T) :
    MarkedReference.{u} b a T :=
  ⟨Ω,m,P,inferInstance,F,inferInstance,inferInstance,N,U,p,.inl ⟨l,c⟩⟩

theorem marked_reference_ae {H : ℝ≥0} (hH : T < H)
    (p : DualOrder.Physical (.marked N) b γ U)
    (l : LineAlmost N b a T H U) (c : MeshAlmost N b a T H) :
    MarkedReference.{u} b a T :=
  ⟨Ω,m,P,inferInstance,F,inferInstance,inferInstance,N,U,p,
    .inr ⟨H,hH,MarkedGrid.read_almost l c⟩⟩

theorem reference_small {L M : ℝ} (ht : 0 < T) (r : MarkedReference.{u} b a T)
    (hs : SchemeTerminal.{u} (ofFixed b) γ T K) : SmallProduct K L M := by
  obtain ⟨Λ,n,Q,ip,G,iG,jG,D,V,p,w⟩ := r
  let _ := n
  let _ := ip
  let _ := iG
  let _ := jG
  rcases w with w|⟨H,hH,h⟩
  · exact small_of_product a (r3_product_at (a:=a) p ht w) hs
  · exact MarkedGrid.almost_small hH p h hs

theorem reference_borel (ht : 0 < T) (r : MarkedReference.{u} b a T)
    (hs : SchemeTerminal.{u} (ofFixed b) γ T K)
    {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) (μ ν : State) :
    value K f μ * value K f ν ≤ value K f (μ+ν) := by
  have h : SmallProduct K L (mass ν+1) := reference_small ht r hs
  exact h.extend_test hs a ht hf μ ν (lt_add_one _)

theorem white_r3_borel (ok : RootAux.Admissible 2 γ) (r : Regularization 2)
    (ht : 0 < T) (hs : SchemeTerminal.{u} r γ T K)
    {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) (μ ν : State) :
    value K f μ * value K f ν ≤ value K f (μ+ν) := by
  obtain ⟨Λ,n,Q,ip,G,iG,jG,D,_,_,_,_⟩ := hs 0
  let _ := n
  let _ := ip
  let _ := iG
  let _ := jG
  obtain ⟨W,_⟩ := DualOrder.white_case D rfl
  obtain ⟨V,p⟩ := DualOrder.physical_exists (.white W) r.asFixed ok
  exact r3_borel (a:=ok) p ht True.intro hs hf μ ν

def StableNear (α γ : ℝ) : Prop :=
  ∀ (δ : Stable.Index), δ.val = α → ∀ (a : RootAux.Admissible δ.val γ)
    (T : ℝ≥0), 0 < T → ∃ ξ R : ℝ, 0 < ξ ∧ 0 < R ∧
    ∀ b : Strong.Fixed δ.val, atThreshold b ξ R →
      (∃ K : Terminal, SchemeTerminal.{u} (ofFixed b) γ T K) → MarkedReference.{u} b a T

/-- A driver is extracted from the realization at the zero initial
state. Thus no existence of a marked space is requested separately. -/
theorem reference_from_realization
    (realized : ∃ K : Terminal, SchemeTerminal.{u} (ofFixed b) γ T K)
    (h : ∀ (Ω : Type u) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
      (N : Stable.MarkedPRM δ P F),
      ∃ U : State → Paths.Process Ω, DualOrder.Physical (.marked N) b γ U ∧
        ((DualOrder.LineTask N b a T U ∧ DualOrder.MeshTask N b a T) ∨
          ∃ H : ℝ≥0, T < H ∧ ReadAlmost N b a T H U)) : MarkedReference.{u} b a T := by
  obtain ⟨K,hs⟩ := realized
  obtain ⟨Λ,n,Q,ip,G,iG,jG,D,_,_,_,_⟩ := hs 0
  let _ := n
  let _ := ip
  let _ := iG
  let _ := jG
  obtain ⟨N,_⟩ := DualOrder.marked_case δ D rfl
  obtain ⟨V,p,r⟩ := h Λ Q G N
  exact ⟨Λ,n,Q,ip,G,iG,jG,N,V,p,r⟩

theorem StableSides.near (h : StableSides.{u} α γ) : StableNear.{u} α γ := by
  intro δ he a T ht
  refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
  intro b _ realized
  apply reference_from_realization realized
  intro Λ n Q ip G iG jG N
  obtain ⟨V,p,l,c⟩ := h δ he Λ Q G N b a T ht
  exact ⟨V,p,.inl ⟨l,c⟩⟩

theorem near_grid (ok : RootAux.Admissible α γ) (h : StableNear.{u} α γ) :
    VanishingGrid.{u} α γ := by
  intro T ht L ε he
  rcases ok.upper.eq_or_lt with ha|ha
  · subst α
    refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
    intro r _ _ K hs f hf _ _
    refine (Eventually.of_forall ?_).frequently
    intro n μ ν _ _ _ _
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ he.le) (value_nn _ _ _)).trans
      (white_r3_borel ok r ht hs hf μ ν)
  · let δ : Stable.Index := ⟨α,ok.lower,ha⟩
    obtain ⟨ξ,R,hξ,hR,H⟩ := h δ rfl ok T ht
    refine ⟨ξ,R,hξ,hR,?_⟩
    intro r hx hr K hs f hf _ _
    refine (Eventually.of_forall ?_).frequently
    intro n μ ν _ _ _ _
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ he.le) (value_nn _ _ _)).trans
      (reference_borel ht (H r.asFixed ⟨hx,hr⟩ ⟨K,hs⟩) hs hf μ ν)

theorem white_near (γ : ℝ) : StableNear.{u} 2 γ := by
  intro δ e
  exact (δ.property.2.ne e).elim

end Unified.Laplace30.ShortTransfer
