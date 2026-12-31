import Unified.Local16.StrongTransport
import SHEUnified.R2B.TerminalMeasureLimit

/- A filtered extension suffices to prove order back on the given space.
No completeness or standard Borel condition is placed on the original
sample space beyond those of the two given solutions. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
namespace Unified.Local16.Strong
open ClockRoot

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {T R : ℝ≥0} {a γ : ℝ} {μ : FiniteMeasure ℝ}
    {u v : Paths.Field Ω} {X Y : Paths.Process Ω}
    {d : Driver P F a} {c : Scheme a}

open TopologicalSpace SHEClosed.Actual.Tight.Series
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

abbrev State := FiniteMeasure ℝ
abbrev Trajectory := ℝ≥0 → State
abbrev Cad := {p : Trajectory // IsCadlag p}

def Dom (x y : Trajectory) := ∀ t, (x t).toMeasure ≤ (y t).toMeasure

omit m in
theorem dense_dom {x y : Trajectory} (hx : IsCadlag x) (hy : IsCadlag y) :
    Dom x y ↔ ∀ n, (x (denseSeq ℝ≥0 n)).toMeasure ≤ (y (denseSeq ℝ≥0 n)).toMeasure := by
  refine ⟨fun h _ => h _,fun h t => ?_⟩
  by_contra hn
  have ht : ∀ᶠ s in 𝓝[>] t, ¬ (x s).toMeasure ≤ (y s).toMeasure :=
    ((hx.isRightContinuous t).tendsto.prodMk_nhds
      (hy.isRightContinuous t).tendsto) (measure_order_closed.isOpen_compl.mem_nhds hn)
  obtain ⟨d,hd,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr hd)
  exact hs hn (h n)

omit m in
theorem dom_meas : MeasurableSet {z : Cad × Cad | Dom z.1.val z.2.val} := by
  have h : {z : Cad × Cad | Dom z.1.val z.2.val} =
      ⋂ n : ℕ, {z : Cad × Cad |
        (z.1.val (denseSeq ℝ≥0 n)).toMeasure ≤ (z.2.val (denseSeq ℝ≥0 n)).toMeasure} := by
    ext z
    simp only [mem_ofPred_eq,mem_iInter,dense_dom z.1.property z.2.property]
  rw [h]
  apply MeasurableSet.iInter
  intro n
  have hu : Measurable (fun z : Cad => z.val (denseSeq ℝ≥0 n)) :=
    (measurable_pi_apply _).comp measurable_subtypeVal
  have hm : Measurable (fun z : Cad × Cad =>
      (z.1.val (denseSeq ℝ≥0 n),z.2.val (denseSeq ℝ≥0 n))) :=
    (hu.comp measurable_fst).prodMk (hu.comp measurable_snd)
  exact hm measure_order_closed.measurableSet

variable {Δ : Type*} [l : MeasurableSpace Δ] {Q : Measure Δ} [IsProbabilityMeasure Q]
  {G : Filtration ℝ≥0 l} [G.IsComplete Q] [G.IsRightContinuous] {p : Δ → Ω}
  {ν : State} {b : Fixed a} {e : Driver Q G a}
  {Z Z' : Paths.Process Δ} {z z' : Paths.Field Δ}

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem descend_order (hp : MeasurePreserving p Q P) (x : Paths.WeakData P F a μ X u)
    (y : Paths.WeakData P F a ν Y v)
    (ho : ∀ᵐ w ∂Q, Dom (fun t => X t (p w)) (fun t => Y t (p w))) :
    ∀ᵐ w ∂P, Dom (fun t => X t w) (fun t => Y t w) := by
  have atTime (t : ℝ≥0) : ∀ᵐ w ∂P, (X t w).toMeasure ≤ (Y t w).toMeasure := by
    have hm : Measurable (fun w => (X t w,Y t w)) :=
      ((x.adapted t).mono (F.le t) le_rfl).prodMk ((y.adapted t).mono (F.le t) le_rfl)
    rw [← hp.map_eq]
    exact (ae_map_iff hp.measurable.aemeasurable (hm measure_order_closed.measurableSet)).mpr
      (ho.mono fun _ hw => hw t)
  filter_upwards [x.cadlag,y.cadlag,ae_all_iff.mpr fun n => atTime (denseSeq ℝ≥0 n)]
    with w hx hy h using (dense_dom hx hy).mpr h

theorem extension_order (hp : MeasurePreserving p Q P)
    (lift : ∀ {μ X u}, SchemePath d b.scheme γ μ X u →
      SchemePath e b.scheme γ μ (fun t w => X t (p w)) (fun t w => u t (p w)))
    (x : SchemePath d b.scheme γ μ X u) (y : SchemePath d b.scheme γ ν Y v)
    (ex : SchemePath e b.scheme γ μ Z z) (ey : SchemePath e b.scheme γ ν Z' z')
    (ho : ∀ᵐ w ∂Q, Dom (fun t => Z t w) (fun t => Z' t w)) :
    ∀ᵐ w ∂P, Dom (fun t => X t w) (fun t => Y t w) := by
  apply descend_order hp (path_equation x).2.1 (path_equation y).2.1
  filter_upwards [pathwise_unique (lift x) ex,pathwise_unique (lift y) ey,ho] with w h k hw t
  change (X t (p w)).toMeasure ≤ (Y t (p w)).toMeasure
  rw [h.1 t,k.1 t]
  exact hw t

theorem white_extension {W : WhiteNoise P F} {V : WhiteNoise Q G} {b : Fixed 2}
    (hp : MeasurePreserving p Q P) (ha : ∀ t, @Measurable Δ Ω (G t) (F t) p)
    (he : ∀ A, (fun z => W.value A (p z)) =ᵐ[Q] V.value A)
    (x : WhitePath W b.scheme γ μ X u) (y : WhitePath W b.scheme γ ν Y v)
    (ex : WhitePath V b.scheme γ μ Z z) (ey : WhitePath V b.scheme γ ν Z' z')
    (ho : ∀ᵐ w ∂Q, Dom (fun t => Z t w) (fun t => Z' t w)) :
    ∀ᵐ w ∂P, Dom (fun t => X t w) (fun t => Y t w) :=
  extension_order (d:=.white W) (e:=.white V) (b:=b) hp
    (fun {_ _ _} h => white_pull (b:=b) hp ha he h) x y ex ey ho

theorem marked_extension {δ : Stable.Index} {D : Stable.MarkedPRM δ P F}
    {E : Stable.MarkedPRM δ Q G} {b : Fixed δ.val}
    (hp : MeasurePreserving p Q P) (ha : ∀ t, @Measurable Δ Ω (G t) (F t) p)
    (he : ∀ A, (fun z => D.count A (p z)) =ᵐ[Q] E.count A)
    (x : MarkedPath D b.scheme γ μ X u) (y : MarkedPath D b.scheme γ ν Y v)
    (ex : MarkedPath E b.scheme γ μ Z z) (ey : MarkedPath E b.scheme γ ν Z' z')
    (ho : ∀ᵐ w ∂Q, Dom (fun t => Z t w) (fun t => Z' t w)) :
    ∀ᵐ w ∂P, Dom (fun t => X t w) (fun t => Y t w) :=
  extension_order (d:=.marked D) (e:=.marked E) (b:=b) hp
    (fun {_ _ _} h => marked_pull (b:=b) hp ha he h) x y ex ey ho

end Unified.Local16.Strong
