import Unified.L15Boundary.OneCut

/-! A full-path identity and pointwise pullback of the killed masses
suffice. Only the killed masses need the extra right continuity. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local16.Strong
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.PairFive.Restart
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u
open SHEUnified.PairFive.Repair
open SHEUnified.Group19.Killed (Right FixedPull simultaneous)
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K A h b k c C c₂ C₂ p₀ : ℝ}
    {X : Paths.Process Ω} {θ η : Ω → Ω} {δ : Ω → State}
    {p n : Trial P F q H a K A h} {E : Type} [MeasurableSpace E]
    {N : ℝ≥0 → Ω → E} {sol : Family E} {μ : State}
    {L : Laws E} {ρ : Measure E} {f : Reader E}
    {α γ ξ R : ℝ} {reg : Fixed α}

theorem globally_measurable (F : Filtration ℝ≥0 m) [F.IsComplete P] {S T : Set Ω}
    (ht : MeasurableSet T) (e : ∀ᵐ w ∂P, w ∈ S ↔ w ∈ T) : MeasurableSet S := by
  have x : P (S \ T) = 0 := by
    exact measure_eq_zero_iff_ae_notMem.mpr (e.mono fun _ hw pair => pair.2 (hw.mp pair.1))
  have y : P (T \ S) = 0 := by
    exact measure_eq_zero_iff_ae_notMem.mpr (e.mono fun _ hw pair => pair.2 (hw.mpr pair.1))
  have mx := F.le 0 _ (Filtration.IsComplete.measurableSet_of_null (𝓕 := F) (μ := P) x 0)
  have my := F.le 0 _ (Filtration.IsComplete.measurableSet_of_null (𝓕 := F) (μ := P) y 0)
  have eq : S = (T \ (T \ S)) ∪ (S \ T) := by
    ext w
    by_cases s : w ∈ S <;> by_cases t : w ∈ T <;> simp [s,t]
  rw [eq]
  exact (ht.diff my).union mx

structure EditsAt (p n : Trial P F q H a K A h) (X : Paths.Process Ω)
    (N : ℝ≥0 → Ω → E) (θ η : Ω → Ω) (δ : Ω → State) (b : ℝ) : Prop where
  edit : Swap P F p.t (N p.t) p.cut n.cut θ η
  maps : MapsTo θ p.cut n.cut
  exit : ExitData p X θ id δ b
  minusMass : ∀ᵐ w ∂P, ∀ v : ℝ≥0, v ≤ 2-n.t →
    n.M (v+n.t) w = gapAt n.cut X n.t id η v w
  plusRight : Right P p.t 2 p.mass
  minusRight : Right P p.t 2 n.mass
  killed : FixedPull P p.cut θ p.t 2 n.mass p.mass

theorem EditsAt.back (e : EditsAt p n X N θ η δ b) (time : n.t = p.t) :
    ExitData n X id η (δ ∘ η) b :=
  backward_exits e.edit time e.exit e.minusMass

theorem EditsAt.same (e : EditsAt p n X N θ η δ b) (time : n.t = p.t) :
    ∀ᵐ w ∂P.restrict p.cut, ∀ c C : ℝ,
      (θ w ∈ n.success c C ↔ w ∈ p.success c C) := by
  have hm := e.edit.forward.move.pull
    (p := fun w => ∀ v : ℝ≥0, v ≤ 2-n.t →
      n.M (v+n.t) w = gapAt n.cut X n.t id η v w) e.minusMass
  have small := simultaneous e.edit.forward.move p.time e.minusRight e.plusRight e.killed
  filter_upwards [hm,ae_restrict_of_ae e.exit.matching,e.edit.left,small,
    ae_restrict_mem (F.le p.t _ p.mc)] with w minus plus back killed hw c C
  rw [time] at minus
  have full : ∀ v : ℝ≥0, v ≤ 2-p.t → n.M (v+p.t) (θ w) = p.M (v+p.t) w := by
    intro v hv
    rw [minus v hv,plus v hv]
    simp only [gapAt,afterCut,indicator_of_mem hw,indicator_of_mem (e.maps hw),id_eq,back]
  have red : ∀ v : ℝ≥0, v ≤ 2-p.t → n.mass (v+p.t) (θ w) = p.mass (v+p.t) w :=
    fun v hv => killed (v+p.t) ⟨le_add_self,(le_tsub_iff_right p.time).mp hv⟩
  change (θ w ∈ n.cut ∧ ∀ v : ℝ≥0, v ≤ 2-n.t → c * (h + v)^H ≤ n.mass (v+n.t) (θ w) ∧
    n.M (v+n.t) (θ w) ≤ C) ↔ (w ∈ p.cut ∧ ∀ v : ℝ≥0, v ≤ 2-p.t →
      c * (h + v)^H ≤ p.mass (v+p.t) w ∧ p.M (v+p.t) w ≤ C)
  rw [time]
  constructor
  · rintro ⟨_,hs⟩
    refine ⟨hw,fun v hv => ?_⟩
    rw [← red v hv,← full v hv]
    exact hs v hv
  · rintro ⟨_,hs⟩
    refine ⟨e.maps hw,fun v hv => ?_⟩
    rw [red v hv,full v hv]
    exact hs v hv

theorem EditsAt.hit (e : EditsAt p n X N θ η δ b) (time : n.t = p.t) (c C : ℝ) :
    ∀ᵐ w ∂P.restrict p.cut, n.hit c C (θ w) = p.hit c C w := by
  filter_upwards [e.same time] with w same
  unfold Trial.hit
  by_cases hw : w ∈ p.success c C
  · rw [indicator_of_mem hw,indicator_of_mem ((same c C).mpr hw)]
  · rw [indicator_of_notMem hw,indicator_of_notMem (mt (same c C).mp hw)]

theorem EditsAt.negative_meas [F.IsComplete P] (e : EditsAt p n X N θ η δ b)
    (time : n.t = p.t) (front : MeasurableSet (p.success c C)) :
    MeasurableSet (n.success c C) := by
  have high := e.edit.pull (p := fun w => ∀ c C : ℝ,
    θ w ∈ n.success c C ↔ w ∈ p.success c C) (e.same time)
  have matchEvent : ∀ᵐ w ∂P.restrict n.cut, w ∈ n.success c C ↔ η w ∈ p.success c C := by
    filter_upwards [high,e.edit.right] with w agree rev
    have h := agree c C
    rw [rev] at h
    exact h
  have cut := F.le n.t _ n.mc
  refine globally_measurable (P := P) F (cut.inter (e.edit.inv front)) ?_
  filter_upwards [(ae_restrict_iff' cut).mp matchEvent] with w hw
  exact ⟨fun good => ⟨good.1,(hw good.1).mp good⟩,fun pair => (hw pair.1).mpr pair.2⟩

end SHEUnified.PairFive.Restart
