import Unified.DotTakeover.G04PrefixR16
open MeasureTheory Set Filter Unified Unified.Stable Unified.Local16
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology
noncomputable section
namespace G04.Dual.Iterate.Data
open Progress Recovery Weights SourceR2 ArcTest

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {j : Index} (D : MarkedPRM j P F) (b : Data)
    {ω : Ω} {r s t : ℝ≥0} {n k : ℕ} {p : Point} {c : ℝ} {μ : Space}

def Forecast (D : MarkedPRM j P F) (ω : Ω) (n : ℕ) (r : ℝ≥0) (μ : Space) :=
  (b.run D n).r ω = ↑r ∧
  (∀ t, r < t → ∀ y, b.stageField D n t ω y = (b.W μ ((t:ℝ)-r) y).toNNReal) ∧
  (∀ t, r ≤ t → b.pathAt D n t ω = flow b.W μ (t-r))

theorem finite_eq (ν : Measure ℝ) [hf : IsFiniteMeasure ν] :
    finite ν = (⟨ν,hf⟩ : Space) := by
  unfold finite
  exact dite_eq_left hf

theorem as_state (hw : GlobalLaw b.α c b.W) (ht : r < t)
    (hu : ∀ y, b.stageField D n t ω y = (b.W μ ((t:ℝ)-r) y).toNNReal) :
    b.state D n t ω = flow b.W μ (t-r) := by
  have he := flow_density hw μ (tsub_pos_of_lt ht)
  rw [NNReal.coe_sub ht.le,← funext hu] at he
  rw [state,← he,finite_eq]
  rfl

theorem initial_forecast (hw : GlobalLaw b.α c b.W) (ω : Ω) :
    b.Forecast D ω 0 0 b.μ := by
  have h (t : ℝ≥0) (y : ℝ) : b.stageField D 0 t ω y =
      (b.W b.μ ((t:ℝ)-((0:ℝ≥0):ℝ)) y).toNNReal := by
    simp only [NNReal.coe_zero,sub_zero]; rfl
  refine ⟨rfl,fun t _ => h t,?_⟩
  intro t ht
  rcases eq_or_lt_of_le ht with e|e
  · subst t; simp [flow,pathAt_zero]
  simp only [pathAt,ite_eq_right e.ne']
  exact b.as_state D hw e (h t)

theorem restart (hw : GlobalLaw b.α c b.W) (hp : b.choice D n ω = some p)
    (hm : mass (b.postState D n ω) < b.L) :
    b.Forecast D ω (n+1) p.1 (b.postState D n ω) := by
  have h (t : ℝ≥0) (ht : p.1 < t) (y : ℝ) : b.stageField D (n+1) t ω y =
      (b.W (b.postState D n ω) ((t:ℝ)-p.1) y).toNNReal := by rw [after_eq D b hp ht,ite_eq_left hm]
  refine ⟨b.arr D hp,h,?_⟩
  intro t ht
  simp only [pathAt,arr D b hp,WithTop.coe_le_coe,ht,ite_true,WithTop.coe_eq_coe,
    not_le.mpr hm,or_false]
  rcases eq_or_lt_of_le ht with e|e
  · subst t; simp [flow]
  rw [ite_eq_right e.ne]
  exact b.as_state D hw e (h t e)

theorem breach_const (hp : b.choice D n ω = some p) (hm : b.L ≤ mass (b.postState D n ω))
    (ht : p.1 ≤ t) :
    b.pathAt D (n+1) t ω = b.postState D n ω := by
  simp only [pathAt,arr D b hp,WithTop.coe_le_coe,ht,ite_true,hm,or_true]

theorem accepted (hb : b.good) (hp : b.choice D n ω = some p) :
    p.1 ∈ Ioc 0 (endTime b.T (b.stop D) ω) ∧
    b.ε ≤ (physicalHit j b.α (b.killed D) ω p).z := by
  have ht : SameTo (b.limitField D) (b.stageField D n) ω p.1 := by
    intro t _ h y
    exact b.before_next D (by rw [arr D b hp]; exact WithTop.coe_le_coe.mpr h) y
  have hx : (ω,p) ∈ admitted j b.α (b.killed D) (b.stop D) b.T (Ici b.ε) := by
    rw [same_pool D b hb]
    exact (pool_iff ht le_rfl).mpr (b.chosen D hp).1.1.1
  exact hx

theorem post_atom (hw : GlobalLaw b.α c b.W) (hp : b.choice D n ω = some p)
    (h : b.Forecast D ω n r μ)
    (hs : b.killed D p.1 ω = b.stageField D n p.1 ω) :
    Atom (flow b.W μ (p.1-r)) (b.postState D n ω)
      p.2.1 (physicalHit j b.α (b.killed D) ω p).z := by
  have hr : r < p.1 := WithTop.coe_lt_coe.mp (h.1.symm.trans_lt (b.chosen D hp).1.1.2)
  have hv := flow_density hw μ (tsub_pos_of_lt hr)
  rw [NNReal.coe_sub hr.le,← funext (h.2.1 _ hr)] at hv
  have hpost : b.postState D n ω = finite (Paths.densityMeasure (b.stageField D n p.1 ω) +
      ENNReal.ofReal (shift j b.α (b.stageField D n p.1 ω p.2.1) p.2.2) • Measure.dirac p.2.1) := by
    unfold choice at hp
    rw [postState,Gate.read,hp]
    rfl
  let : IsFiniteMeasure (ENNReal.ofReal (shift j b.α (b.stageField D n p.1 ω p.2.1)
      p.2.2) • Measure.dirac p.2.1) := finite_mark _ _
  unfold Atom
  simp only [physicalHit,hs,hpost,← hv]
  rw [finite_eq]
  rfl

def Clean (D : MarkedPRM j P F) (ω : Ω) (n : ℕ) := ∀ i < n, b.breach D i ω = ⊤

theorem clean_succ (h : b.Clean D ω n) (hm : mass (b.postState D n ω) < b.L) :
    b.Clean D ω (n+1) := by
  intro k hk
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hl|rfl
  · exact h k hl
  exact ite_eq_right hm.not_ge

theorem not_yet (h : b.Clean D ω n) : b.arrival D n ω ≤ b.massTime D ω := by
  refine le_iInf fun i => ?_
  rcases lt_or_ge i n with hi|hi
  · rw [h i hi]; exact le_top
  unfold breach
  split_ifs
  · exact b.arr_mono D ω hi
  exact le_top

theorem mass_hit (h : b.Clean D ω n) (hp : b.choice D n ω = some p)
    (hm : b.L ≤ mass (b.postState D n ω)) : b.massTime D ω = ↑p.1 := by
  rw [← arr D b hp]
  refine le_antisymm ?_ (b.not_yet D h)
  have hi : b.massTime D ω ≤ b.breach D n ω := iInf_le _ _
  rwa [breach,ite_eq_left hm] at hi

theorem end_le : (endTime b.T (b.stop D) ω : WithTop ℝ≥0) ≤ b.massTime D ω := by
  rw [coe_end,stop,first]
  exact min_le_of_right_le (min_le_left _ _)

theorem end_finite (ha : 0 < b.α) (ω : Ω) :
    fuel b.α (fun t => b.killed D t ω) (slab 0 (endTime b.T (b.stop D) ω)) < ∞ := by
  rw [← Measure.restrict_apply_univ,← occ_fuel]
  exact (first_cap ha.le ω).trans_lt ENNReal.ofReal_lt_top

end G04.Dual.Iterate.Data
