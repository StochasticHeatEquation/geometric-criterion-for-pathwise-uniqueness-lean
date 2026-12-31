import Unified.Theory14.Point

open Classical MeasureTheory ProbabilityTheory Set Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14

variable {d : ℕ} {M Ω : Type} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {F : Filtration ℝ≥0 m}
    {S : Scheme d M} {start : State d} {v : ℝ} {time : M → ℝ}
    {flow : ℝ → ℝ → State d →o State d} {B : Set M} {post pre : ℝ → State d}

/-- Input points accepted by the threshold evaluated at their own pre-state. -/
def acceptedSet (S : Scheme d M) (v : ℝ) (time : M → ℝ) (B : Set M)
    (pre : ℝ → State d) : Set M :=
  {x | x ∈ B ∧ 0 < time x ∧ time x ≤ v ∧ S.accept x (pre (time x))}

/-- Local identities of the interlaced process. The pre-state is only
used at input times. The gap rule for post-states includes a zero gap. -/
structure Interlaces (S : Scheme d M) (start : State d) (v : ℝ) (time : M → ℝ)
    (flow : ℝ → ℝ → State d →o State d) (B : Set M) (post pre : ℝ → State d) : Prop where
  init : post 0 = start
  before : ∀ s x, x ∈ B → 0 ≤ s → s < time x → time x ≤ v →
    (∀ b ∈ acceptedSet S v time B pre, s < time b → time b < time x → False) →
    pre (time x) = flow s (time x) (post s)
  jump : ∀ x ∈ acceptedSet S v time B pre, post (time x) = S.update x (pre (time x))
  quiet : ∀ s t, 0 ≤ s → s ≤ t → t ≤ v →
    (∀ b ∈ acceptedSet S v time B pre, s < time b → time b ≤ t → False) →
    post t = flow s t (post s)

def Interlaces.path (h : Interlaces S start v time flow B post pre)
    (fin : (acceptedSet S v time B pre).Finite) : Path S start v time flow B where
  state := post
  init := h.init
  accepted := fin.toFinset
  valid _ hx := by
    have hm := fin.mem_toFinset.mp hx
    exact ⟨hm.1,hm.2.1,hm.2.2.1⟩
  advance s x hs hst htv gap := by
    have no (hx : x ∉ acceptedSet S v time B pre) :
        post (time x) = flow s (time x) (post s) := by
      apply h.quiet s (time x) hs hst.le htv
      intro b hb hsb hbx
      exact hx (gap b (fin.mem_toFinset.mpr hb) hsb hbx ▸ hb)
    by_cases hx : x ∈ B
    · have he := h.before s x hx hs hst htv (by
        intro b hb hsb hbx
        exact hbx.ne (congrArg time (gap b (fin.mem_toFinset.mpr hb) hsb hbx.le)))
      rw [ite_eq_left hx, ← he, Scheme.step]
      split
      · exact h.jump x ⟨hx,hs.trans_lt hst,htv,by assumption⟩
      · rw [he]
        apply no
        intro ha
        exact (by assumption : ¬ S.accept x (pre (time x))) ha.2.2.2
    · rw [ite_eq_right hx]
      exact no (fun ha => hx ha.1)
  finish s hs hsv gap := by
    apply h.quiet s v hs hsv le_rfl
    intro b hb hsb _
    exact hsb.not_ge (gap b (fin.mem_toFinset.mpr hb))

/-- Association of the two exponential tests of the actual interlaced chain.
Only the terminal time is required to be measurable. -/
theorem interlaced_covariance [StandardBorelSpace Ω] (D : MarkedPRM a P F)
    (S : Scheme d Point) (start : State d) (hv : 0 < v)
    (flow : ℝ → ℝ → State d →o State d)
    (V U : Ω → ℝ → State d) (mv : Measurable fun ω => V ω v)
    (evolve : ∀ᵐ ω ∂P, Interlaces S start v (fun x => (x.1 : ℝ)) flow
      {x | D.N ω {x} ≠ 0} (V ω) (U ω))
    (finite : ∀ᵐ ω ∂P, (acceptedSet S v (fun x => (x.1 : ℝ))
      {x | D.N ω {x} ≠ 0} (U ω)).Finite)
    {l : ℝ} (hl : 0 < l) (x y : State d) :
    0 ≤ covariance (fun ω => test l x (V ω v)) (fun ω => test l y (V ω v)) P := by
  refine point_path_covariance D S start hv flow mv ?_ hl x y
  filter_upwards [evolve,finite] with ω h hf using ⟨h.path hf,rfl⟩

#print axioms Interlaces.path
#print axioms interlaced_covariance
end Unified.Theory14
