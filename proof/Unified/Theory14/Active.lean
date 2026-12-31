import Unified.Theory14.CoordinateGap

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Dual

variable {D : Finset ℤ} {L : Model D} {T : ℝ≥0} {Ω : Type}
    {N : ℤ → Ω → Measure Raw} {τ : Ω → WithTop ℝ≥0}
    {X U : ℝ≥0 × Ω → ℤ → ℝ} {ω : Ω}

/-- Keep the crossing itself. The zero switch is strictly after the stop. -/
def active (τ : Ω → WithTop ℝ≥0) (X : ℝ≥0 × Ω → ℤ → ℝ) (q : ℝ≥0 × Ω) :=
  if 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ τ q.2 then X q else 0

def changes (L : Model D) (N : ℤ → Ω → Measure Raw) (τ : Ω → WithTop ℝ≥0)
    (X U : ℝ≥0 × Ω → ℤ → ℝ) (ω : Ω) : Prop :=
  ∀ r, active τ X (r,ω) ≠ active τ U (r,ω) → ∃ i ∈ D, ∃ p : Raw,
    p.1 = r ∧ 1 ≤ N i ω {p} ∧ 0 < p.2.2 ∧
      p.2.2 ≤ L.l * L.e i * (active τ U (r,ω) i) ^ L.α

theorem changes.same (hc : changes L N τ X U ω)
    (safe : (T : WithTop ℝ≥0) < τ ω) {r : ℝ≥0} (hr : r ∈ Ioc 0 T)
    (none : ∀ a ∈ arrivals L N τ U ω, a.2.1 ≠ r) :
    X (r,ω) = U (r,ω) := by
  by_contra ne
  have ht := And.intro hr.1 ((WithTop.coe_le_coe.mpr hr.2).trans safe.le)
  obtain ⟨i,hi,p,rfl,hp,ha,hb⟩ := hc r (by simpa only [active,ite_eq_left ht] using ne)
  exact none (i,p) ⟨hi,hp,ha,hb⟩ rfl

theorem trivial_gap (L : Model D) (s : ℝ) (x : Vec D) : gap L s s x x := by
  refine ⟨fun _ => x,⟨le_rfl,fun _ => continuousOn_const,?_⟩,rfl,rfl⟩
  exact fun _ hr => (hr.1.not_ge hr.2.le).elim

/-- Convert actual, untagged site equations to the path equations.
No update is assumed at a rejected probe, including a probe at T. -/
theorem Coordinates.dynamics (h : Coordinates L T N τ X U ω)
    (safe : (T : WithTop ℝ≥0) < τ ω) (ok : legal L T N ω)
    (pos : ∀ r : ℝ≥0, (r : WithTop ℝ≥0) < τ ω → ∀ i ∈ D, 0 ≤ X (r,ω) i)
    (left : ∀ r : ℝ≥0, 0 < r → (r : WithTop ℝ≥0) ≤ τ ω → ∀ i ∈ D,
      Tendsto (fun t => X (t,ω) i) (𝓝[<] r) (𝓝 (U (r,ω) i)))
    (hc : changes L N τ X U ω) :
    Dynamics L T (points D N ω) (pack D (X (0,ω))) (sample D X ω) (sample D U ω) := by
  have pu := pre_positive safe pos left
  have image := arrivals_image safe ok pu
  refine ⟨by simp [sample],?_,?_,?_⟩
  · intro s p _ hs hst ht quiet
    apply h.pre_gap safe pos left hs hst ht
    rw [← image]
    rintro _ ⟨b,hb,rfl⟩
    exact quiet b hb
  · intro p hp i
    have ar := (arrival_iff safe ok pu p).mpr hp
    have ht := (ok p hp.1).1
    have px := pos p.2.1 ((WithTop.coe_le_coe.mpr ht.2).trans_lt safe)
    simp only [sample,time,Real.toNNReal_coe,pack_site px,pack_site (pu _ ht)]
    have eq := h.jump (untag p) ar i i.property
    simpa only [untag,Subtype.val_inj] using eq
  · intro s t hs hst ht quiet
    rcases hst.eq_or_lt with rfl | hst
    · exact trivial_gap _ _ _
    have hg := h.pre_gap safe pos left hs hst ht (by
      rw [← image]
      rintro _ ⟨b,hb,rfl⟩ h1 h2
      exact quiet b hb h1 h2.le)
    have h0 := hs.trans_lt hst
    have he := Real.coe_toNNReal t h0.le
    have tt : t.toNNReal ∈ Ioc 0 T :=
      ⟨Real.toNNReal_pos.mpr h0,NNReal.coe_le_coe.mp (he.trans_le ht)⟩
    have eq := hc.same safe tt (by
      rw [← image]
      rintro _ ⟨b,hb,rfl⟩ hb'
      have et : time b = t := (congrArg NNReal.toReal hb').trans he
      exact quiet b hb (hst.trans_eq et.symm) et.le)
    change gap L s t _ (pack D (X (t.toNNReal,ω)))
    rw [eq]
    exact hg

end Unified.Theory14.Dual
