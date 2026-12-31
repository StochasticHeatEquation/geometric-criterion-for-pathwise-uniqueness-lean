import Unified.Laplace30.OrderPairLaw

/-! It suffices to verify the estimates once per coefficient and time.
A different input can witness the marked sign. No law or independence
assumption on the two coordinates is added. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open Unified.Local16
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.DualOrder
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Local16.ClockRoot (Driver)
universe u
set_option maxHeartbeats 520000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {U : State → Paths.Process Ω}
    {d : Driver P F α} {b : Fixed α} {a : Admissible α γ}

def OnePair (a : Admissible α γ) (T : ℝ≥0) (b : Fixed α) : Prop :=
  α < 2 →
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (_ : F.IsComplete P) (_ : F.IsRightContinuous)
    (d : Driver P F α) (U : State → Paths.Process Ω), Physical d b γ U ∧
      RemainingPair T U d b a

theorem pair_inputs (ht : 0 < T) (p : Physical d b γ U) (r : RemainingPair T U d b a) :
    ReadSource U T d b a ∧ SignSource T d b a := by
  cases d with
  | white W => exact ⟨white_read_actual a ht p,trivial⟩
  | marked N => exact r

theorem Physical.continuous_one (p : Physical d b γ U)
    (ht : 0 < T) (r : OnePair.{u} a T b) (μ ν : State) :
    ContinuousCorrelation P T ν (U (μ+ν)) (U μ) := by
  by_cases ha : α < 2
  · obtain ⟨Λ,l,Q,ip,G,iG,jG,e,V,k,v⟩ := r ha
    let _ := l
    let _ := ip
    let _ := iG
    let _ := jG
    obtain ⟨z,s⟩ := pair_inputs (d:=e) ht k v
    exact k.transfer p a T (continuous_from_sources ht z s μ ν)
  · have he : α = 2 := le_antisymm a.upper (le_of_not_gt ha)
    subst α
    obtain ⟨x,hx⟩ := p (μ+ν)
    obtain ⟨y,hy⟩ := p μ
    exact white_pairs a (d:=d) (b:=b) hx hy T ht

theorem pairs_once (a : Admissible α γ)
    (r : ∀ (b : Fixed α) (T : ℝ≥0), 0 < T → OnePair.{u} a T b) :
    ContinuousPairs.{u} α γ := by
  intro Ω m P ip F iF jF d b μ ν X Y x y hx hy T ht
  obtain ⟨U,p⟩ := physical_exists d b a
  exact p.versions hx hy (p.continuous_one ht (r b T ht) μ ν)

theorem Physical.laplace_one (p : Physical d b γ U)
    (ht : 0 < T) (r : OneRealization.{u} a T b) :
    ∀ (f : ℝ → ℝ), (∀ x, 0 ≤ f x) → (∃ B, ∀ x, f x ≤ B) →
      UniformDecay {f} → Set.Finite {x | ¬ ContinuousAt f x} →
      StartConvex (value (laws P U T) f) ∧ Multiplies (value (laws P U T) f) := by
  obtain ⟨Λ,l,Q,ip,G,iG,jG,e,V,k,v⟩ := r
  let _ := l
  let _ := ip
  let _ := iG
  let _ := jG
  obtain ⟨z,t⟩ := pass_inputs (d:=e) a ht k v
  obtain ⟨Y,h,g⟩ := realize_grid ht z t
  rw [p.cross_law k a T]
  rintro f hn ⟨B,hb⟩ hd he
  exact continuum_laplace b a.lower a.upper a.power a.sub ht (h.pass g)
    (h.compare a ht (all_dual b a T)) k.heat hn hb hd he

theorem product_one (K : Terminal)
    (realized : ∀ μ : State, ∃ (X : Paths.Process Ω) (u : Paths.Field Ω),
      SchemePath d b.scheme γ μ X u ∧ P.map (X T) = K μ)
    (ht : 0 < T) (r : OneRealization.{u} a T b)
    {f : ℝ → ℝ} {L : ℝ} (cf : Continuous f) (hf : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ L) :
    Multiplies (value K f) := by
  choose X x hx eq using realized
  have p : Physical d b γ X := fun μ => ⟨x μ,hx μ⟩
  obtain ⟨Λ,l,Q,ip,G,iG,jG,e,V,k,v⟩ := r
  let _ := l
  let _ := ip
  let _ := iG
  let _ := jG
  obtain ⟨z,t⟩ := pass_inputs (d:=e) a ht k v
  have he : K = laws Q V T := (show laws P X T = K from funext eq).symm.trans (p.cross_law k a T)
  rw [he]
  exact k.product_actual a ht z t cf hf hb

theorem laplace_order_one (p : Physical d b γ U) (ht : 0 < T)
    (r : OneRealization.{u} a T b) (c : OnePair.{u} a T b) :
    (∀ (f : ℝ → ℝ), (∀ x, 0 ≤ f x) → (∃ B, ∀ x, f x ≤ B) →
      UniformDecay {f} → Set.Finite {x | ¬ ContinuousAt f x} →
      StartConvex (value (laws P U T) f) ∧ Multiplies (value (laws P U T) f)) ∧
    ∀ {μ ν : State} {X Y : Paths.Process Ω} {x y : Paths.Field Ω},
      SchemePath d b.scheme γ (μ+ν) X x → SchemePath d b.scheme γ μ Y y →
      BorelCorrelation P T ν X Y := by
  refine ⟨p.laplace_one ht r,?_⟩
  intro μ ν X Y x y hx hy
  exact ordinary_order a hx hy ht (p.versions hx hy (p.continuous_one ht c μ ν))

end Unified.Laplace30.DualOrder
