import SHEUnified.R3.AcceptedMarks

open MeasureTheory Set Filter Topology Unified.Theory14 Unified.Theory14.Dual
open scoped NNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} {Ω : Type} {L : Model D}
    {N : ℤ → Ω → Measure Raw} {V W : ℝ≥0 × Ω → ℤ → ℝ} {ω : Ω} {f : ℤ → ℝ}

/-- All path properties are simultaneous on the half-line. The time
parameter in the drift equation is real, the fields use nonnegative time.
The accepted set contains the actual input marks with their sites. -/
structure GlobalDynamics (L : Model D) (N : ℤ → Ω → Measure Raw) (f : ℤ → ℝ)
    (V W : ℝ≥0 × Ω → ℤ → ℝ) (ω : Ω) : Prop where
  init : ∀ i ∈ D, V (0,ω) i = f i
  bounded : ∀ T : ℝ≥0, ∃ R : ℝ, ∀ r ≤ T, mass L (V (r,ω)) < R
  finite : ∀ T : ℝ≥0, {p ∈ acceptedMarks L N W ω | p.2.1 ≤ T}.Finite
  simple : InjOn (fun p => p.2.1) (acceptedMarks L N W ω)
  right : ∀ r : ℝ≥0, ∀ i ∈ D, ContinuousWithinAt (fun t => V (t,ω) i) (Ici r) r
  left : ∀ r : ℝ≥0, 0 < r → ∀ i ∈ D,
    Tendsto (fun t => V (t,ω) i) (𝓝[<] r) (𝓝 (W (r,ω) i))
  drift : ∀ r : ℝ, 0 < r → (∀ p ∈ acceptedMarks L N W ω, (p.2.1 : ℝ) ≠ r) →
    ∀ i ∈ D, HasDerivAt (fun t : ℝ => V (t.toNNReal,ω) i)
      (rawDrift L (V (r.toNNReal,ω)) i) r
  jump : ∀ p ∈ acceptedMarks L N W ω, ∀ i ∈ D,
    V (p.2.1,ω) i = W (p.2.1,ω) i + if p.1 = i then p.2.2.1 / L.l else 0
  changes : ∀ r : ℝ≥0, 0 < r → (V (r,ω) ≠ W (r,ω) ↔
    ∃ p ∈ acceptedMarks L N W ω, p.2.1 = r)

theorem path_of_cover (simple : InjOn time (points D (positive N) ω))
    (cover : ∀ t : ℝ≥0, ∃ T : ℝ≥0, t < T ∧ WindowLaw L T N f V W ω) :
    GlobalDynamics L N f V W ω := by
  have jumps (p) (hp : p ∈ acceptedMarks L N W ω) (i) (hi : i ∈ D) :
      V (p.2.1,ω) i = W (p.2.1,ω) i + if p.1 = i then p.2.2.1 / L.l else 0 := by
    obtain ⟨T,ht,h⟩ := cover p.2.1
    refine h.coords.jump p ?_ i hi
    rw [window_arrivals h.ok]
    exact ⟨hp,ht.le⟩
  refine ⟨?_,?_,?_,marks_simple simple L W,?_,?_,?_,jumps,?_⟩
  · obtain ⟨_,_,h⟩ := cover 0
    exact h.init
  · intro t
    obtain ⟨T,ht,h⟩ := cover t
    obtain ⟨R,hR⟩ := h.bound
    exact ⟨R,fun r hr => hR r (hr.trans ht.le)⟩
  · intro t
    obtain ⟨T,ht,h⟩ := cover t
    exact h.finite.subset fun _ hp => ⟨hp.1,hp.2.trans ht.le⟩
  · intro r
    obtain ⟨_,hr,h⟩ := cover r
    exact h.coords.right r hr
  · intro r hr
    obtain ⟨_,ht,h⟩ := cover r
    exact h.left r ⟨hr,ht.le⟩
  · intro r hr quiet i hi
    obtain ⟨T,ht,h⟩ := cover r.toNNReal
    have hrt : r < (T : ℝ) := by
      have e := NNReal.coe_lt_coe.mpr ht
      rwa [Real.coe_toNNReal r hr.le] at e
    refine h.coords.eqn r ⟨hr,hrt⟩ ?_ i hi
    rw [window_arrivals h.ok]
    exact fun p hp => quiet p hp.1
  · intro r hr
    constructor
    · intro ne
      obtain ⟨T,ht,h⟩ := cover r
      have activeTime := And.intro hr (WithTop.coe_le_coe.mpr ht.le)
      obtain ⟨i,hi,p,he,hm,ha,hq⟩ := h.changes r (by
        simpa only [active,ite_eq_left activeTime] using ne)
      have hit : (i,p) ∈ arrivals L (window T N) (fun _ => ↑T) W ω := by
        refine ⟨hi,hm,ha,?_⟩
        change p.2.2 ≤ L.l * L.e i *
          ((if 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ ↑T then W (p.1,ω) else 0) i) ^ L.α
        rw [he]
        exact hq
      rw [window_arrivals h.ok] at hit
      exact ⟨(i,p),hit.1,he⟩
    · rintro ⟨p,hp,rfl⟩ eq
      have hj := jumps p hp p.1 hp.1
      rw [eq,ite_eq_left rfl] at hj
      have pos : 0 < p.2.2.1 / L.l := div_pos (L.hε.trans_le hp.2.2.2.1) L.hl
      exact (lt_add_of_pos_right _ pos).ne hj

theorem diagonal_dynamics [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {A : LayerFamily L P F N f} {k : ℕ → ℕ} (h : StableRecord A k ω) :
    GlobalDynamics L N f (diagonalPost A k) (diagonalPre A k) ω :=
  path_of_cover h.1 (covering_windows h)

end SHEUnified.R3
