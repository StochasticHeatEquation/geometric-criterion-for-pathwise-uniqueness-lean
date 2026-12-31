import Unified.Theory01.PowerJoin

open MeasureTheory Set Filter SheTheorem Unified.Absorption
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Theory01.PowerHeat

variable {α c R h t r A B d : ℝ} {v w g f : Field} {μ : Start}

variable {a b : ℝ} {ν : Start}

/-- Totalize the endpoint map away from the mass sublevel used in a construction. -/
def endpoint (v : Field) (a : ℝ) : Start :=
  let m := volume.withDensity (fun y => ENNReal.ofReal (v a y))
  if e : m univ < ⊤ then ⟨m,⟨e⟩⟩ else 0

theorem endpoint_at (s : Evolution α c h R μ v) (ha : a ∈ Ioc 0 h) :
    AtTime v a (endpoint v a) := by
  obtain ⟨ν,e⟩ := state_exists (v:=v) (a:=a) (s.local_solution.space a ha)
    (fun y => (s.limit_cone.range a ha y).1)
  have f : (volume.withDensity (fun y => ENNReal.ofReal (v a y))) univ < ⊤ := by
    rw [← e]
    exact measure_lt_top _ _
  unfold AtTime endpoint
  dsimp only
  erw [dite_eq_left f]
  rfl

theorem endpoint_joint_time {V : Family} (j : Joint V) :
    Measurable (fun p : Start × ℝ => endpoint (V p.1) p.2) := by
  let m := fun μ : Start × ℝ => volume.withDensity (fun y => ENNReal.ofReal (V μ.1 μ.2 y))
  have hm : Measurable m := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp only [m,withDensity_apply _ hS]
    apply Measurable.lintegral_prod_right
    unfold Joint at j
    exact (j.comp (f:=fun z : (Start × ℝ) × ℝ => (z.1.1,z.1.2,z.2)) (by fun_prop)).ennreal_ofReal
  have hm' : MeasurableSet {μ | m μ univ < ⊤} :=
    measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp hm) measurable_const
  have e (μ : Start × ℝ) : (endpoint (V μ.1) μ.2).toMeasure = if m μ univ < ⊤ then m μ else 0 := by
    unfold endpoint
    by_cases q : m μ univ < ⊤
    · erw [dite_eq_left q,ite_eq_left q]
      rfl
    erw [dite_eq_right q,ite_eq_right q]
    rfl
  have h : Measurable (fun μ : Start × ℝ => (endpoint (V μ.1) μ.2).toMeasure) := by
    simp_rw [e]
    exact Measurable.ite hm' hm measurable_const
  exact h.subtype_mk

theorem endpoint_joint {V : Family} (j : Joint V) (a : ℝ) :
    Measurable (fun μ => endpoint (V μ) a) :=
  (endpoint_joint_time j).comp (f:=fun μ => (μ,a)) (measurable_id.prodMk measurable_const)

def Covers (α c h M : ℝ) (V : Family) :=
  Joint V ∧ ∀ μ : Start, μ.toMeasure.real univ ≤ M → Evolution α c h (radius M) μ (V μ)

theorem Covers.append {M : ℝ} {V W : Family} (s : Covers α c a M V) (u : Covers α c b M W) :
    Covers α c (a+b) M (fun μ => paste a (V μ) (W (endpoint (V μ) a))) := by
  constructor
  · have j := u.1
    unfold Joint at j
    exact Measurable.ite (measurableSet_le measurable_snd.fst measurable_const) s.1
      (j.comp (f:=fun z : Start × ℝ × ℝ => (endpoint (V z.1) a,z.2.1-a,z.2.2))
        (( (endpoint_joint s.1 a).comp measurable_fst).prodMk (by fun_prop)))
  intro μ hm
  have p := s.2 μ hm
  have i : a ∈ Ioc 0 a := ⟨p.horizon,le_rfl⟩
  have e := endpoint_at p i
  exact p.join e (u.2 _ ((p.next_mass i e).trans hm))

theorem long_enough (hh : 0 < h) (a : ℝ) : ∃ n : ℕ, a ≤ ((n:ℝ)+1)*h := by
  obtain ⟨n,hn⟩ := exists_nat_gt (a/h)
  exact ⟨n,(div_le_iff₀ hh).mp (by linarith)⟩

theorem cover (ha : 1 < α) (hu : α ≤ 2) (hc : 0 ≤ c) {M : ℝ} (hm : 0 ≤ M)
    (ha' : 0 < a) : ∃ V : Family, Covers α c a M V := by
  obtain ⟨h,hp,s⟩ := uniform_setup ha hu hc hm
  have base : Covers α c h M (localFlow α c) := ⟨local_joint α c,fun μ e => (s μ e).solved⟩
  have grow (n : ℕ) : ∃ V : Family, Covers α c (((n:ℝ)+1)*h) M V := by
    induction n with
    | zero => exact ⟨localFlow α c,by simpa using base⟩
    | succ n ih =>
      obtain ⟨V,p⟩ := ih
      rw [show (((n+1:ℕ):ℝ)+1)*h = ((n:ℝ)+1)*h + h by push_cast; ring]
      exact ⟨_,p.append base⟩
  obtain ⟨n,hn⟩ := long_enough hp a
  obtain ⟨V,p⟩ := grow n
  exact ⟨V,p.1,fun μ e => (p.2 μ e).restrict ha' hn⟩


end Unified.Theory01.PowerHeat
