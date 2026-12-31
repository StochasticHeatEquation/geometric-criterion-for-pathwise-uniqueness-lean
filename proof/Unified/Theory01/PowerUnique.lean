import Unified.Theory01.PowerExtend

open MeasureTheory Set Filter SheTheorem Unified.Absorption
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Theory01.PowerHeat

variable {α c R h t r A B d : ℝ} {v w g f : Field} {μ : Start}

variable {a b : ℝ} {ν : Start}

/-- Compare two solutions even when their construction radii differ. -/
theorem Evolution.unique (p : Evolution α c a R μ v) (q : Evolution α c a B μ w)
    (it : t ∈ Ioc 0 a) (x : ℝ) : v t x = w t x := by
  obtain ⟨h,hp,u⟩ := uniform_setup p.lower p.upper p.coeff
    (measureReal_nonneg : 0 ≤ μ.toMeasure.real univ)
  have short {ν : Start} {b : ℝ} {f g : Field} (hm : ν.toMeasure.real univ ≤ μ.toMeasure.real univ)
      (s : Evolution α c b R ν f) (z : Evolution α c b B ν g) {r : ℝ}
      (i : r ∈ Ioc 0 b) (j : r ≤ h) (y : ℝ) : f r y = g r y := by
    have k := u ν hm
    have k' : Setup α c r (radius (μ.toMeasure.real univ)) ν :=
      ⟨k.lower,k.upper,k.coeff,i.1,k.rad,k.mass,
        (cost_mono k.lower k.upper k.coeff k.rad ⟨i.1,j⟩).trans k.small⟩
    have ss := s.restrict i.1 i.2
    have zz := z.restrict i.1 i.2
    exact (k'.unique ss.limit_cone (fun _ => ss.fixed) ⟨i.1,le_rfl⟩ y).trans
      (k'.unique zz.limit_cone (fun _ => zz.fixed) ⟨i.1,le_rfl⟩ y).symm
  have many (n : ℕ) {ν : Start} {b r : ℝ} {f g : Field}
      (hm : ν.toMeasure.real univ ≤ μ.toMeasure.real univ)
      (s : Evolution α c b R ν f) (z : Evolution α c b B ν g)
      (i : r ∈ Ioc 0 b) (j : r ≤ ((n:ℝ)+1)*h) (y : ℝ) : f r y = g r y := by
    induction n generalizing ν b r f g with
    | zero => exact short hm s z i (by simpa using j) y
    | succ n ih =>
      by_cases d : r ≤ h
      · exact short hm s z i d y
      have bh := lt_of_not_ge d
      have k : h ∈ Ioc 0 b := ⟨hp,bh.le.trans i.2⟩
      have e := endpoint_at s k
      have e' : AtTime g h (endpoint f h) := by
        have eq : f h = g h := funext (short hm s z k le_rfl)
        unfold AtTime at e ⊢
        rw [← eq]
        exact e
      have l := sub_pos.mpr bh
      have m : h+(r-h) ≤ b := by linarith [i.2]
      have j' : r-h ≤ ((n:ℝ)+1)*h := by push_cast at j; linarith
      have E := ih ((s.next_mass k e).trans hm) (s.tail hp l m e) (z.tail hp l m e')
        ⟨l,le_rfl⟩ j'
      simpa only [shift,show h+(r-h)=r by ring] using E
  obtain ⟨n,hn⟩ := long_enough hp t
  exact many n le_rfl p q it hn x


end Unified.Theory01.PowerHeat
