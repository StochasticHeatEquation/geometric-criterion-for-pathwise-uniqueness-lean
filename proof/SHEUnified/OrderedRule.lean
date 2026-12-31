import SHEUnified.ChainLimits
import SHEUnified.WindowCorrelation

open MeasureTheory Set Unified.Theory14
open scoped NNReal
noncomputable section
namespace SHEUnified

variable {M : Type} [MeasurableSpace M] [StandardBorelSpace M] {d : ℕ} {v : ℝ}

/-- The domain of genuine finite timed inputs. A time equal to the
observation endpoint is permitted, and the zero-length list is included. -/
def validTuples (M : Type) (v : ℝ) (n : ℕ) : Set (Fin n → ℝ × M) :=
  {a | timeOrdered (List.ofFn a) ∧ ∀ p ∈ List.ofFn a, p.1 ∈ Ioc 0 v}

theorem validTuples_measurable (M : Type) [MeasurableSpace M] [StandardBorelSpace M]
    (v : ℝ) (n : ℕ) : MeasurableSet (validTuples M v n) := by
  have eq : validTuples M v n = {a | timeOrdered (List.ofFn a)} ∩
      ⋂ i : Fin n, {a | (a i).1 ∈ Ioc 0 v} := by
    ext a
    simp [validTuples,List.mem_ofFn]
  rw [eq]
  exact (timeOrdered_measurable n).inter
    (MeasurableSet.iInter fun i => (measurable_pi_apply i).fst measurableSet_Ioc)

variable (S : Scheme d (ℝ × M)) (f : State d) (F : ℝ → ℝ → State d →o State d)

/-- Measurability of the actual output on ordered inputs is equivalent
to the guarded formulation. Nothing needs to be supplied off this domain. -/
theorem measurable_construction_iff (v : ℝ) :
    MeasurableConstruction S f F v ↔
      ∀ n, Measurable fun a : validTuples M v n => observe S f F (List.ofFn a.val) v := by
  have eq (n : ℕ) : (validTuples M v n).domRestrict
      (fun a => finiteTerminal S f F v (List.ofFn a)) =
      fun a => observe S f F (List.ofFn a.val) v := by
    funext a
    exact if_pos (And.intro a.property.1 a.property.2)
  constructor
  · intro h n
    rw [← eq n]
    exact (h n).comp measurable_subtype_coe
  · intro h n
    apply measurable_of_restrict_of_restrict_compl (validTuples_measurable M v n)
    · rw [eq n]
      exact h n
    · have outside : (validTuples M v n)ᶜ.domRestrict
          (fun a => finiteTerminal S f F v (List.ofFn a)) = fun _ => f := by
        funext a
        have hn : ¬ (timeOrdered (List.ofFn a.val) ∧
            ∀ p ∈ List.ofFn a.val, p.1 ∈ Ioc 0 v) := a.property
        exact if_neg hn
      rw [outside]
      exact measurable_const

/-- Any measurable interlacing construction on actual finite input
tuples suffices. Its pre- and post-state functions need not coincide
with the chosen implementation or be jointly measurable in time. -/
theorem construction_of_ordered_interlacing (flow : FlowOn v F) (hv : 0 < v)
    (h : ∀ n, ∃ W : validTuples M v n → State d, Measurable W ∧
      ∀ a : validTuples M v n, ∃ X U : ℝ → State d, Interlaces S f v Prod.fst F (range a.val) X U ∧ W a = X v) :
    MeasurableConstruction S f F v := by
  apply (measurable_construction_iff S f F v).mpr
  intro n
  obtain ⟨W,mw,step⟩ := h n
  have eq : W = fun a => observe S f F (List.ofFn a.val) v := by
    funext a
    obtain ⟨X,U,hx,hv'⟩ := step a
    let w := List.ofFn a.val
    have hw : timeOrdered w := a.property.1
    have ht : ∀ p ∈ w, p.1 ∈ Ioc 0 v := a.property.2
    have pts : range a.val = {p | p ∈ w} := by ext p; simp [w,List.mem_ofFn]
    rw [pts] at hx
    have simple : InjOn Prod.fst {p | p ∈ w} := by
      intro p hp q hq he
      by_contra hn
      letI : Std.Symm (fun x y : ℝ × M => x.1 ≠ y.1) := ⟨fun _ _ h => h.symm⟩
      have pair : w.Pairwise (fun x y => x.1 ≠ y.1) := List.Pairwise.imp (fun h => h.ne) hw
      exact pair.forall hp hq hn he
    have fin : (acceptedSet S v Prod.fst {p | p ∈ w} U).Finite :=
      w.finite_toSet.subset (fun _ hp => hp.1)
    obtain ⟨hy,fy⟩ := replay_interlaces S f F flow hv hw ht
    exact hv'.trans ((common_path_terminal hv simple (hx.path fin) (hy.path fy)).trans
      (replay_terminal S f F ht))
  rw [← eq]
  exact mw

end SHEUnified
