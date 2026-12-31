import Unified.Theory14.Factor

open MeasureTheory ProbabilityTheory Set Filter Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14

variable {M Ω : Type} [MeasurableSpace M] [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {F : Filtration ℝ≥0 m}
    {d : ℕ} {η : Measure M}

namespace Grid
variable (E : Grid M η) (S : Scheme d M) (start : State d) (v : ℝ)
    (time : M → ℝ) (flow : ℝ → ℝ → State d →o State d)

/-- The input and an accepted path are witnesses, not additional observables. -/
def Terminal (z : E.Code) (u : State d) : Prop :=
  ∃ A : Set M, (∀ t j, (A ∩ E.cell t j).Finite) ∧
    (∀ t j, 0 < z.val t j ↔ ∃ x ∈ A, x ∈ E.cell t j) ∧
    InjOn time A ∧ ∃ p : Path S start v time flow A, u = p.state v

theorem terminal_unique (hv : 0 < v) (z : E.Code) (u w : State d)
    (hu : E.Terminal S start v time flow z u)
    (hw : E.Terminal S start v time flow z w) : u = w := by
  suffices order : ∀ r s, E.Terminal S start v time flow z r →
      E.Terminal S start v time flow z s → r ≤ s from le_antisymm (order _ _ hu hw) (order _ _ hw hu)
  rintro _ _ ⟨A,_,sa,_,p,rfl⟩ ⟨B,lb,sb,tb,q,rfl⟩
  have sub : A ⊆ B :=
    E.cells.include_sets (z := z) (w := z) lb sa sb (Eventually.of_forall fun _ => le_rfl)
  obtain ⟨es,tail,hp,hq⟩ := merge_paths p q hv sub tb
  rw [hp,hq]
  exact tail.monotone (S.compare_run es le_rfl)

end Grid

/-- The joint law suffices on an arbitrary probability space. -/
theorem marked_joint_covariance (D : MarkedPRM a P F) {e : M → Point} (he : MeasurableEmbedding e)
    (E : Grid M ((intensity a).comap e))
    (S : Scheme d M) (start : State d) {v : ℝ} (hv : 0 < v)
    (flow : ℝ → ℝ → State d →o State d)
    {Z : Ω → E.Code} (hz : Measurable Z)
    (rep : ∀ᵐ ω ∂P, ∀ t j, D.N ω (e '' E.cell t j) = ((Z ω).val t j : ℝ≥0∞))
    {Y : Ω → State d} (hy : Measurable Y)
    (joint : ∀ᵐ p ∂P.map (fun ω => (Z ω,Y ω)),
      E.Terminal S start v (fun x => ((e x).1 : ℝ)) flow p.1 p.2)
    {l : ℝ} (hl : 0 < l) (x y : State d) :
    0 ≤ covariance (fun ω => test l x (Y ω)) (fun ω => test l y (Y ω)) P := by
  classical
  obtain ⟨V,G,mv,mg,ok,hterm⟩ := terminal_section hz hy _
    (E.terminal_unique S start v _ flow hv) joint
  let pts (z : E.Code) := if h : z ∈ G then (hterm z h).choose else ∅
  have good (z : E.Code) (h : z ∈ G) :
      (∀ t j, (pts z ∩ E.cell t j).Finite) ∧
      (∀ t j, 0 < z.val t j ↔ ∃ a ∈ pts z, a ∈ E.cell t j) ∧
      InjOn (fun a => ((e a).1 : ℝ)) (pts z) ∧
      ∃ p : Path S start v (fun a => ((e a).1 : ℝ)) flow (pts z), V z = p.state v := by
    rw [show pts z = (hterm z h).choose by simp [pts,h]]
    exact (hterm z h).choose_spec
  refine marked_covariance D he E S start hv _ flow pts V mv Y mg ?_
    (fun z h => (good z h).1) (fun z h => (good z h).2.1) (fun z h => (good z h).2.2.1)
    (fun z h => (good z h).2.2.2) hl x y
  filter_upwards [rep,ok] with ω hr ho using ⟨Z ω,ho.1,hr,ho.2⟩

/-- On a standard Borel source only the original path realization is needed. -/
theorem marked_path_covariance [StandardBorelSpace Ω]
    (D : MarkedPRM a P F) {e : M → Point} (he : MeasurableEmbedding e)
    (E : Grid M ((intensity a).comap e))
    (S : Scheme d M) (start : State d) {v : ℝ} (hv : 0 < v)
    (flow : ℝ → ℝ → State d →o State d)
    {Y : Ω → State d} (hy : Measurable Y)
    (paths : ∀ᵐ ω ∂P, ∃ p : Path S start v (fun x => ((e x).1 : ℝ)) flow
      (atoms e (D.N ω)), Y ω = p.state v)
    {l : ℝ} (hl : 0 < l) (x y : State d) :
    0 ≤ covariance (fun ω => test l x (Y ω)) (fun ω => test l y (Y ω)) P := by
  obtain ⟨Z,hz,rep,_,_⟩ := Grid.marked_code D he E
  apply marked_joint_covariance D he E S start hv flow hz rep hy _ hl x y
  have : MeasurableEq (E.Code × State d) := by
    let f (p : E.Code × State d) := (p.1.val,p.2)
    have mf : Measurable f := (measurable_subtypeVal.comp measurable_fst).prodMk measurable_snd
    have inj : Function.Injective f := fun _ _ eq =>
      Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (by have h := congrArg Prod.snd eq; exact h)
    constructor
    have diag : diagonal (E.Code × State d) = {p | f p.1 = f p.2} :=
      Set.ext fun _ => inj.eq_iff.symm
    rw [diag]
    exact measurableSet_eq_fun (mf.comp measurable_fst) (mf.comp measurable_snd)
  apply ae_image (hz.prodMk hy)
  filter_upwards [driver_support D he E Z rep, paths] with ω hs hp
  exact ⟨atoms e (D.N ω),hs.2.1,hs.2.2,hs.1,hp⟩

#print axioms Grid.terminal_unique
#print axioms marked_joint_covariance
#print axioms marked_path_covariance
end Unified.Theory14
