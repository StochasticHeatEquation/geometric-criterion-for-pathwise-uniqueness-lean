import Unified.Theory14.KilledBalance

open MeasureTheory Set Unified.Theory14 Unified.Theory14.Dual Unified.Theory14.Candidates
open scoped NNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} {L : Model D} {R : ℝ} {x y : Profile}
    {a b : Memory} {p : Tag} {w : List Tag} {t : ℝ≥0}

def DomainLE (D : Finset ℤ) (x y : Profile) : Prop := ∀ i ∈ D, x i ≤ y i

theorem domain_mass (L : Model D) (h : DomainLE D x y) : mass L x ≤ mass L y :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) L.hl.le

/-- No hypothesis on auxiliary coordinates outside the lattice. -/
theorem domain_move (L : Model D) (t : ℝ≥0) (h : DomainLE D x y) :
    DomainLE D (Killed.move L t x) (Killed.move L t y) := by
  have hi : Killed.inside (D := D) x ≤ Killed.inside y := fun i => h i i.property
  intro i hD
  rw [Killed.move,dite_eq_left hD,Killed.move,dite_eq_left hD]
  exact Killed.evolve_order L t hi ⟨i,hD⟩

theorem domain_accept (h : DomainLE D x y) (hx : Nonneg D x) (hp : accept L x p) :
    accept L y p := by
  refine ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (hx _ hp.1) (h _ hp.1) (zero_le_one.trans L.hα.le))
    (mul_nonneg L.hl.le (indicator_nonneg L ⟨p.1,hp.1⟩))

theorem step_time (L : Model D) (R : ℝ) (ha : a.1 ≤ p.2.1) :
    (step (Killed.drift L) R a p).1 ≤ p.2.1 := by
  rw [step]
  split
  · exact le_rfl
  · exact ha

/-- Compare two memories at a candidate. If only the upper state fires,
the lower memory retains its older time, so use the flow restart law. -/
theorem step_below (ha : mass L a.2 < R) (hb : mass L b.2 < R)
    (hpa : a.1 ≤ p.2.1) (hpb : b.1 ≤ p.2.1)
    (cmp : DomainLE D (evolve (Killed.drift L) a p.2.1) (evolve (Killed.drift L) b p.2.1))
    (upper : mass L (step (Killed.drift L) R b p).2 < R) :
    mass L (step (Killed.drift L) R a p).2 < R ∧
    ∀ t : ℝ≥0, p.2.1 ≤ t →
      DomainLE D (evolve (Killed.drift L) (step (Killed.drift L) R a p) t)
        (evolve (Killed.drift L) (step (Killed.drift L) R b p) t) := by
  classical
  let G := Killed.drift L
  let u := evolve G a p.2.1
  let v := evolve G b p.2.1
  have hu : Nonneg D u := Killed.move_pos L _ _
  by_cases af : accept L u p
  · have bf := domain_accept cmp hu af
    have ea : step G R a p = (p.2.1,addMark L u p) := by rw [step,ite_eq_left ⟨ha,af⟩]
    have eb : step G R b p = (p.2.1,addMark L v p) := by rw [step,ite_eq_left ⟨hb,bf⟩]
    have le : DomainLE D (addMark L u p) (addMark L v p) :=
      fun i hi => add_le_add (cmp i hi) le_rfl
    rw [eb] at upper
    rw [ea,eb]
    exact ⟨(domain_mass L le).trans_lt upper,fun t _ => domain_move L (t-p.2.1) le⟩
  · have ea : step G R a p = a := by simp [step,af,u]
    rw [ea]
    refine ⟨ha,?_⟩
    intro t ht
    rw [Killed.restart L a hpa ht]
    by_cases bf : accept L v p
    · have eb : step G R b p = (p.2.1,addMark L v p) := by rw [step,ite_eq_left ⟨hb,bf⟩]
      rw [eb]
      have le : DomainLE D u (addMark L v p) := by
        intro i hi
        refine (cmp i hi).trans (le_add_of_nonneg_right ?_)
        split
        · exact div_nonneg (L.hε.le.trans bf.2.1) L.hl.le
        · exact le_rfl
      exact domain_move L (t-p.2.1) le
    · have eb : step G R b p = b := by simp [step,bf,v]
      rw [eb,Killed.restart L b hpb ht]
      exact domain_move L _ cmp

/-- A safe upper pass through a common ordered candidate list prevents
the lower pass from hitting the level. There is no assumption that both
memories have the same last accepted time. -/
theorem run_below (hw : Ordered w) (hw0 : ∀ p ∈ w, t ≤ p.2.1)
    (ha : mass L a.2 < R) (hta : a.1 ≤ t) (htb : b.1 ≤ t)
    (cmp : ∀ s : ℝ≥0, t ≤ s →
      DomainLE D (evolve (Killed.drift L) a s) (evolve (Killed.drift L) b s))
    (upper : mass L (run (Killed.drift L) R b w).2 < R) :
    mass L (run (Killed.drift L) R a w).2 < R := by
  induction w generalizing t a b with
  | nil => exact ha
  | cons p w ih =>
    let G := Killed.drift L
    obtain ⟨hs,ho⟩ := List.pairwise_cons.mp hw
    have ht := hw0 p List.mem_cons_self
    have before := safe_before G R upper
    have after := safe_before G R (w := w) (a := step G R b p) upper
    obtain ⟨safe,le⟩ := step_below (p := p) ha before (hta.trans ht) (htb.trans ht) (cmp _ ht) after
    exact ih (t := p.2.1) (a := step G R a p) (b := step G R b p) ho
      (fun _ hp => (hs _ hp).le) safe (step_time L R (hta.trans ht))
      (step_time L R (htb.trans ht)) le upper

theorem crossing_below (hw : Ordered w) (hxy : DomainLE D x y)
    (hy : (t : WithTop ℝ≥0) < crossing (Killed.drift L) R y w) :
    (t : WithTop ℝ≥0) < crossing (Killed.drift L) R x w := by
  let G := Killed.drift L
  have ht : mass L (run G R (initial y) (through t w)).2 < R :=
    lt_of_not_ge (mt (crossing_le G R y hw t).mpr hy.not_ge)
  have h0 : mass L (initial x).2 < R := (domain_mass L hxy).trans_lt (safe_before G R ht)
  have ho : Ordered (through t w) := List.Pairwise.filter _ hw
  have h := run_below (t := 0) (a := initial x) (b := initial y) ho
    (fun _ _ => zero_le) h0 le_rfl le_rfl (fun s _ => domain_move L (s - 0) hxy) ht
  exact lt_of_not_ge (mt (crossing_le G R x hw t).mp h.not_ge)

end SHEUnified.R3
