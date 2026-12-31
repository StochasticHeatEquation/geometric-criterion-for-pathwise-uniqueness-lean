import Unified.Theory01.PowerUnique

open MeasureTheory Set Filter SheTheorem Unified.Absorption
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Theory01.PowerHeat

variable {α c R h t r A B d : ℝ} {v w g f : Field} {μ : Start}

variable {a b : ℝ} {ν : Start}

theorem Evolution.replace (s : Evolution α c h R μ v) (m : Measurable (Function.uncurry w))
    (eq : ∀ t ∈ Ioc 0 h, ∀ x, w t x = v t x) : Evolution α c h R μ w := by
  refine ⟨s.lower,s.upper,s.coeff,s.horizon,s.rad,s.mass,⟨m,?_⟩,?_⟩
  · intro t ht x
    rw [eq t ht x]
    exact s.limit_cone.range t ht x
  intro t ht x
  rw [eq t ht x,s.fixed ht x]
  exact step_congr _ _ _ (fun r hr y => (eq r ⟨hr.1,hr.2.le.trans ht.2⟩ y).symm) x

/-- A single family for all initial measures and all positive times.
The sequence stabilizes pointwise, including on the closed right endpoint. -/
theorem joint_global (ha : 1 < α) (hu : α ≤ 2) (hc : 0 ≤ c) :
    ∃ V : Family, Joint V ∧ ∀ μ : Start, ∀ h : ℝ, 0 < h →
      ∃ R : ℝ, Evolution α c h R μ (V μ) := by
  have e (n : ℕ) : ∃ V : Family, Covers α c ((n:ℝ)+1) ((n:ℝ)+1) V :=
    cover ha hu hc (by positivity) (by positivity)
  choose F k using e
  let V : Family := fun μ t x => limsup (fun n => F n μ t x) atTop
  have j : Joint V :=
    Measurable.limsup (f:=fun n (p : Start × ℝ × ℝ) => F n p.1 p.2.1 p.2.2)
      (fun n => (k n).1)
  refine ⟨V,j,fun μ h hh => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (max (μ.toMeasure.real univ) h)
  have l (m : ℕ) (hm : n ≤ m) : Evolution α c h (radius ((m:ℝ)+1)) μ (F m μ) := by
    have b := hn.trans_le (Nat.cast_le.mpr hm)
    exact ((k m).2 μ (by linarith [(le_max_left _ _).trans b.le])).restrict hh
      (by linarith [(le_max_right _ _).trans b.le])
  have p := l n le_rfl
  refine ⟨_,p.replace (j.sectionMeas μ) ?_⟩
  intro t ht x
  have z : Tendsto (fun m => F m μ t x) atTop (𝓝 (F n μ t x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    exact p.unique (l m hm) ht x
  exact z.limsup_eq

structure GlobalLaw (α c : ℝ) (V : Family) : Prop where
  joint : Joint V
  law : ∀ μ : Start, ∀ h : ℝ, 0 < h → LocalLaw α c h μ (V μ)
  state : ∀ μ : Start, ∀ a : ℝ, 0 < a →
    AtTime (V μ) a (endpoint (V μ) a) ∧
      (endpoint (V μ) a).toMeasure.real univ ≤ μ.toMeasure.real univ
  restart : ∀ μ ν : Start, ∀ a : ℝ, 0 < a → AtTime (V μ) a ν →
    ∀ t : ℝ, 0 < t → ∀ x, V μ (a+t) x = V ν t x
  unique : ∀ μ : Start, ∀ h R : ℝ, ∀ v : Field, Evolution α c h R μ v →
    ∀ t ∈ Ioc 0 h, ∀ x, v t x = V μ t x

theorem absorbing_heat_step (ha : 1 < α) (hu : α ≤ 2) (hc : 0 ≤ c) :
    ∃ V : Family, GlobalLaw α c V := by
  obtain ⟨V,j,k⟩ := joint_global ha hu hc
  refine ⟨V,j,?_,?_,?_,?_⟩
  · intro μ h hh
    obtain ⟨_,p⟩ := k μ h hh
    exact p.local_solution
  · intro μ a hp
    obtain ⟨_,p⟩ := k μ a hp
    have i : a ∈ Ioc 0 a := ⟨hp,le_rfl⟩
    have e := endpoint_at p i
    exact ⟨e,p.next_mass i e⟩
  · intro μ ν a hp e t ht x
    obtain ⟨_,p⟩ := k μ (a+t) (add_pos hp ht)
    obtain ⟨_,q⟩ := k ν t ht
    exact (p.tail hp ht le_rfl e).unique q ⟨ht,le_rfl⟩ x
  · intro μ h R v p t it x
    obtain ⟨_,q⟩ := k μ h p.horizon
    exact p.unique q it x


end Unified.Theory01.PowerHeat
