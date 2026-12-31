import Unified.Theory14.DualTime

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Dual

variable {D : Finset ℤ} (L : Model D) {Ω : Type}
abbrev Raw := ℝ≥0 × ℝ × ℝ

/-- Each site uses its own (time, mass, threshold) measure, already
restricted to the horizon and cutoff as in Theory13.Horizon. -/
def points (D : Finset ℤ) (N : ℤ → Ω → Measure Raw) (ω : Ω) : Set (Mark D) :=
  {p | 1 ≤ N p.1.val ω {p.2}}

def taken (T : ℝ≥0) (B : Set (Mark D)) (U : ℝ → Vec D) : Set (Mark D) :=
  {p | p ∈ B ∧ 0 < time p ∧ time p ≤ (T : ℝ) ∧ L.ε ≤ p.2.2.1 ∧ 0 < p.2.2.2 ∧
    p.2.2.2 ≤ L.l * L.e p.1.val * (U (time p) (site p.1) : ℝ) ^ L.α}

def gap (s t : ℝ) (a b : Vec D) :=
  ∃ y, Arc L s t y ∧ y s = a ∧ y t = b

theorem gap_flow {s t : ℝ} {a b : Vec D} (h : gap L s t a b) : b = flow L s t a := by
  obtain ⟨y,hy,rfl,rfl⟩ := h
  exact arc_flow hy

/-- The actual path equations on the horizon. U is the pre-state, V is
the post-state. Neither an order hypothesis nor a chosen flow occurs here. -/
structure Dynamics (T : ℝ≥0) (B : Set (Mark D)) (f : Vec D) (V U : ℝ → Vec D) : Prop where
  init : V 0 = f
  before : ∀ s p, p ∈ B → 0 ≤ s → s < time p → time p ≤ (T : ℝ) →
    (∀ b ∈ taken L T B U, s < time b → time b < time p → False) →
    gap L s (time p) (V s) (U (time p))
  jump : ∀ p ∈ taken L T B U, ∀ i : ↥D, (V (time p) (site i) : ℝ) =
    (U (time p) (site i) : ℝ) + if p.1 = i then p.2.2.1 / L.l else 0
  quiet : ∀ s t, 0 ≤ s → s ≤ t → t ≤ (T : ℝ) →
    (∀ b ∈ taken L T B U, s < time b → time b ≤ t → False) →
    gap L s t (V s) (V t)

variable {L} {T : ℝ≥0} {f : Vec D} {B : Set (Mark D)} {V U : ℝ → Vec D}

theorem Dynamics.interlaces (h : Dynamics L T B f V U) :
    Interlaces (scheme L) f T time (flow L) B V U where
  init := h.init
  before s p hp hs ht hv g := gap_flow L (h.before s p hp hs ht hv g)
  jump p hp := by
    funext j
    obtain ⟨i,rfl⟩ := (D.orderIsoOfFin rfl).symm.surjective j
    apply NNReal.coe_injective
    exact (h.jump p hp i).trans (update_at L hp.2.2.2 i).symm
  quiet s t hs hst ht g := gap_flow L (h.quiet s t hs hst ht g)

/-- Match the arrival set in Theory13.Horizon at a level not crossed
by T. This implication only uses the upper bound by the localized rate. -/
theorem finite_of_arrivals {N : ℤ → Ω → Measure Raw} {ω : Ω}
    {q : ℤ → ℝ≥0 × Ω → ℝ}
    (arrivals : {a : ℤ × Raw | a.1 ∈ D ∧ 1 ≤ N a.1 ω {a.2} ∧
      0 < a.2.2.2 ∧ a.2.2.2 ≤ q a.1 (a.2.1,ω)}.Finite)
    (bound : ∀ p ∈ taken L T (points D N ω) U,
      rate L p.1 (U (time p)) ≤ q p.1.val (p.2.1,ω)) :
    (taken L T (points D N ω) U).Finite := by
  let g (p : Mark D) := (p.1.val,p.2)
  have inj : Function.Injective g := by
    intro p r he
    have he' := congrArg Prod.snd he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) he'
  apply (arrivals.preimage inj.injOn).subset
  intro p hp
  exact ⟨p.1.property,hp.1,hp.2.2.2.2.1,hp.2.2.2.2.2.trans (bound p hp)⟩

variable [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Exponential association for the truncated lattice dual on the original
site measures. The only probabilistic input about the noise is its Poisson
point law. Nonexplosion and the path equations are separate hypotheses. -/
theorem covariance_of_dynamics (L : Model D) (hT : 0 < T) (f : Vec D)
    (N : ℤ → Ω → Measure Raw) (I : Input P (intensity L T) (points D N))
    (V U : Ω → ℝ → Vec D) (mv : Measurable fun ω => V ω T)
    (hd : ∀ᵐ ω ∂P, Dynamics L T (points D N ω) f (V ω) (U ω))
    (hf : ∀ᵐ ω ∂P, (taken L T (points D N ω) (U ω)).Finite)
    (x y : Vec D) :
    0 ≤ covariance (fun ω => test L.l x (V ω T)) (fun ω => test L.l y (V ω T)) P := by
  refine I.path_covariance (scheme L) f (NNReal.coe_pos.mpr hT) time (flow L)
    mv (simple I) ?_ L.hl x y
  filter_upwards [hd,hf] with ω h fin using ⟨h.interlaces.path fin,rfl⟩

end Unified.Theory14.Dual
