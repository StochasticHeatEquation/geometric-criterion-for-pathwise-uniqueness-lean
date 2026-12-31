import Unified.Laplace30.OrderPhysicalInput

/-! A single actual finite equation, on the specified physical input.
All comparisons below are simultaneous for all times on one event. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix
namespace Unified.Laplace30.DualOrder.Pass
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Local16.ClockRoot (Driver)
open Theory12 (sites seed SiteEquation zeroOutside cellMeasure)
open Theory12.DC30 (horizon horizon_pos horizon_cofinal)
open Unified.Laplace30.DualOrder.Lattice (Profile cone vector_mem)
set_option maxHeartbeats 460000
universe u v
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {Λ : Type v} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 l} [G.IsComplete Q] [G.IsRightContinuous]
    {α γ : ℝ} {d : Driver P F α} {b : Fixed α} {a : Admissible α γ}
    {Y : GridFamily Ω} {k : ℕ} {x y : Theory11.State (domain k)}
    {X Z : Ω → Theory11.Path (domain k)}

def Solves (x : Theory11.State (domain k)) (X : Ω → Theory11.Path (domain k)) :
    {α : ℝ} → Driver P F α → Fixed α → Admissible α γ → Prop
  | _, .white W, b, _ => ∃ (μ : State) (J : SiteField Ω (k+2)),
      seed (k+2) μ.toMeasure = x ∧ ∀ t : ℝ, 0 ≤ t →
        SiteEquation W μ.toMeasure t b.ξ γ (fun s ω => X ω s) J
  | _, .marked N, b, a => Theory11.Forever (jumpModel b a k) N (fun _ => 0) (fun _ => x) X

def path (Y : GridFamily Ω) (k : ℕ) (p : Profile) (ω : Ω) (t : ℝ≥0) :=
  vector k (Y k p t ω)

omit [F.IsComplete P] in
theorem realizes (h : ActualGrids Y d b a) (k : ℕ) {p : Profile}
    (hp : p ∈ cone (domain k)) :
    Solves (vector k p) (path Y k p) d b a := by
  cases d with
  | white W =>
    obtain ⟨μ,U,J,hs,hu,eq⟩ := (show AllWhite W b γ Y from h) k p hp
    have e : path Y k p = fun ω t => U t ω := by
      funext ω t
      unfold path
      rw [eq]
      exact congrFun (read_cells k U t) ω
    rw [e]
    exact ⟨μ,J,hs,hu⟩
  | marked N =>
    obtain ⟨U,hu,eq⟩ := (show MarkedGrids N b a Y from h) k p hp
    have e : path Y k p = U := by
      funext ω t
      unfold path
      rw [eq]
      exact congrFun (read_cells k (fun t ω => U ω t) t) ω
    rw [e]
    exact hu

omit [F.IsComplete P] in
theorem realizes_vector (h : ActualGrids Y d b a) (hx : 0 ≤ x) :
    Solves x (path Y k (zeroOutside (domain k) x)) d b a := by
  have q := realizes h k (vector_mem hx)
  rw [vector_extend] at q
  exact q

omit [F.IsComplete P] in
theorem realizes_seed (h : ActualGrids Y d b a) (k : ℕ) (μ : State) :
    Solves (seed (k+2) μ.toMeasure) (path Y k (start k μ)) d b a :=
  realizes h k (start_nonneg k μ)

theorem Solves.nonneg (h : Solves x X d b a) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ X ω t := by
  cases d with
  | white W =>
    obtain ⟨μ,J,_,g⟩ := h
    have hp (r) := Theory12.site_nonneg (Nat.succ_pos (k+1)) (horizon_pos r).le
      b.pos ((by norm_num : (0:ℝ) ≤ 1/2).trans a.power) a.sub.le (g _ (horizon_pos r).le)
    filter_upwards [ae_all_iff.mpr hp] with ω hw t
    obtain ⟨r,hr⟩ := horizon_cofinal t
    exact hw r t hr.le
  | marked N =>
    filter_upwards [Theory11.forever_order (isStoppingTime_const F 0) h h] with ω hw t
    exact (hw le_rfl t bot_le).2 hx

theorem Solves.order (h : Solves x X d b a) (g : Solves y Z d b a) (hx : x ≤ y) :
    ∀ᵐ ω ∂P, ∀ t, X ω t ≤ Z ω t := by
  cases d with
  | white W =>
    obtain ⟨μ,J,hs,f⟩ := h
    obtain ⟨ν,K,hs',f'⟩ := g
    have ord : seed (k+2) μ.toMeasure ≤ seed (k+2) ν.toMeasure := by rw [hs,hs']; exact hx
    have hp (r) := Theory12.site_order (Nat.succ_pos (k+1)) (horizon_pos r).le b.pos
      ((by norm_num : (0:ℝ) ≤ 1/2).trans a.power) a.sub.le
      (f _ (horizon_pos r).le) (f' _ (horizon_pos r).le) ord
    filter_upwards [ae_all_iff.mpr hp] with ω hw t
    obtain ⟨r,hr⟩ := horizon_cofinal t
    exact hw r t hr.le
  | marked N =>
    filter_upwards [Theory11.forever_order (isStoppingTime_const F 0) h g] with ω hw t
    exact (hw hx t bot_le).1

theorem Solves.unique (h : Solves x X d b a) (g : Solves x Z d b a) : X =ᵐ[P] Z := by
  filter_upwards [h.order g le_rfl,g.order h le_rfl] with ω h₁ h₂
  exact funext fun t => le_antisymm (h₁ t) (h₂ t)

theorem Solves.law {e : Driver Q G α} {V : Λ → Theory11.Path (domain k)}
    (h : Solves x X d b a) (g : Solves x V e b a) : P.map X = Q.map V := by
  cases d with
  | white W =>
    obtain ⟨W',e'⟩ := white_case e rfl
    change e = .white W' at e'
    subst e
    obtain ⟨μ,J,hs,f⟩ := h
    obtain ⟨ν,K,hs',f'⟩ := g
    exact Theory12.DC30.site_unique_law (Nat.succ_pos (k+1)) b.pos
      ((by norm_num : (0:ℝ) ≤ 1/2).trans a.power) a.sub.le f f' (hs.trans hs'.symm)
  | @marked δ N =>
    obtain ⟨N',e'⟩ := marked_case δ e rfl
    change e = .marked N' at e'
    subst e
    exact Theory12.DC30.marked_unique_law h g

end Unified.Laplace30.DualOrder.Pass
