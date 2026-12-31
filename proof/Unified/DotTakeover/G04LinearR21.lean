import Unified.DotTakeover.G04PositiveR20
open MeasureTheory Set Filter Unified Unified.Stable Unified.Local16
open Unified.Theory01.PowerHeat G04.Canonical SHEClosed.Actual.Tight
open scoped NNReal ENNReal Topology
noncomputable section
namespace G04.Dual

namespace NoJump
open ArcTest Progress

abbrev P : Measure Unit := Measure.dirac ()
abbrev F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit) := ⊤

theorem rc : F.IsRightContinuous := ⟨le_top⟩

theorem complete : F.IsComplete P := by
  constructor
  intro s hs t
  have he : s = ∅ := by
    by_contra hn
    obtain ⟨⟨⟩,h⟩ := ne_empty_iff_nonempty.mp hn
    simp [P,Measure.dirac_apply' _ s.to_countable.measurableSet,h] at hs
  rw [he]
  exact MeasurableSet.empty

def whole (W : Iterate.Family) (μ : Iterate.Space) : Paths.Field Unit :=
  fun t _ y => (W μ t y).toNNReal

def V (W : Iterate.Family) (μ : Iterate.Space) : Paths.Process Unit :=
  fun t _ => flow W μ t

def edge (W : Iterate.Family) (μ : Iterate.Space) (α B : ℝ) (T : ℝ≥0) :=
  endTime T (cap T α (whole W μ) B) ()

def density (W : Iterate.Family) (μ : Iterate.Space) (α B : ℝ) (T : ℝ≥0) : Paths.Field Unit :=
  fun t _ y => if t ≤ edge W μ α B T then (W μ t y).toNNReal else 0

variable {α γ B ε L : ℝ} {W : Iterate.Family} {μ : Iterate.Space} {T : ℝ≥0}

theorem pred (hw : GlobalLaw α 1 W) (μ : Iterate.Space) (B : ℝ) (T : ℝ≥0) :
    Paths.PredictableField F.predictable (density W μ α B T) := by
  let : MeasurableSpace (ℝ≥0 × Unit) := F.predictable
  have h : Measurable (fun p : (ℝ≥0 × Unit) × ℝ => p.1.1) :=
    (SheTheorem.Picard.predictable_time (F:=F)).comp measurable_fst
  exact Measurable.ite (measurableSet_le h measurable_const)
    (measurable_real_toNNReal.comp (Measurable.comp hw.joint
      (measurable_const.prodMk ((measurable_coe_nnreal_real.comp h).prodMk measurable_snd))))
    measurable_const

theorem same (hw : GlobalLaw α 1 W) (ha : 0 < α) (μ : Iterate.Space) (B : ℝ) (T : ℝ≥0) :
    endTime T (cap T α (density W μ α B T) B) () = edge W μ α B T := by
  have he : SameTo (density W μ α B T) (whole W μ) () (edge W μ α B T) :=
    fun _ _ ht _ => ite_eq_left ht
  have hf : ClockRoot.accrued α (whole W μ) () T ≠ ∞ := by
    rw [← fuel_eq ha.le]
    apply ne_of_lt
    apply fuel_fin (μ:=μ) hw
    intro t _ y
    simp [whole]
  apply le_antisymm
  · have h := (before_iff (T:=T) (B:=B) (α:=α) (v:=density W μ α B T) (ω:=())).mp le_rfl
    by_contra! ht
    have hl := h.2 _ ht
    rw [clock_eq he le_rfl,edge,cap_eq] at hl
    change ClockRoot.B T α (whole W μ) (ENNReal.ofReal B) () < ENNReal.ofReal B at hl
    rw [ClockRoot.B_min hf] at hl
    have hnot : ClockRoot.accrued α (whole W μ) () T < ENNReal.ofReal B :=
      lt_of_not_ge fun hle => hl.not_ge (le_min le_rfl hle)
    rw [edge,cap_eq,ClockRoot.hit,RootAux.first_top (ClockRoot.accrued_mono _ _ _) hnot] at ht
    exact ht.not_ge h.1
  have h := (before_iff (T:=T) (B:=B) (α:=α) (v:=whole W μ) (ω:=())).mp le_rfl
  exact before_iff.mpr ⟨h.1,fun t ht => (clock_eq he ht.le).trans_lt (h.2 t ht)⟩

theorem realized (hw : GlobalLaw α 1 W) (ha : 0 < α) (hL : mass μ < L) (B : ℝ) (T : ℝ≥0) :
    Future (fun t => density W μ α B T t ()) (fun t => V W μ t ()) ⊤ α 1 L T
      (endTime T (cap T α (density W μ α B T) B) ()) 0 μ [] := by
  apply ArcTest.last (r:=0) (R:=endTime T (cap T α (density W μ α B T) B) ()) hw _ bot_le (min_le_left _ _) hL rfl
  · intro t _
    rw [tsub_zero]; rfl
  intro t ht y
  rw [same hw ha] at ht
  simp [density,ht.2]

theorem actual (ha : 1 < α ∧ α ≤ 2) (hγ : 1 / α ≤ γ ∧ γ < 1) (hj : α * γ = 1)
    (hw : GlobalLaw α 1 W) (he : 0 < ε ∧ ε ≤ 1) (hL : 1 + mass μ < L) (hB : 0 < B) (T : ℝ≥0) :
    Raw P F μ (V W μ) (density W μ α B T) (fun _ => ⊤) (fun _ => [])
      α γ .linear ε L B T ∧
    MildAt P μ (V W μ) (density W μ α B T) (cap T α (density W μ α B T) B)
      (fun _ => []) α .linear ε T := by
  have h := realized hw (zero_lt_one.trans ha.1) (show mass μ < L by linarith) B T
  refine ⟨⟨ha,hγ,hj.symm,he,hL,hB,ae_of_all _ (fun _ => by simp [V,flow]),
    fun _ => measurable_const,pred hw _ _ _,ae_of_all _ (fun _ => h.cadlag),
    fun _ => MeasurableSet.const _,ae_of_all _ (fun _ t ht _ => h.below _ bot_le ht),
    ae_of_all _ (fun _ t ht _ => h.cross _ bot_le ht),?_,?_,?_,?_,?_⟩,?_⟩
  · refine ae_of_all _ ?_
    rintro ⟨⟩ t ht y
    change endTime T (cap T α (density W μ α B T) B) () < t at ht
    rw [same hw (zero_lt_one.trans ha.1)] at ht
    exact ite_eq_right ht.not_ge
  · refine ae_of_all _ ?_
    rintro ⟨⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact h.density s.toNNReal ⟨Real.toNNReal_pos.mpr hs.1,Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
  · simp
  · refine ae_of_all _ ?_
    rintro ⟨⟩
    rw [occ_fuel,← NNReal.coe_zero]
    exact h.arcs
  · intro g _ k _ _
    refine ⟨(measurable_of_countable _).aestronglyMeasurable,?_,?_⟩ <;>
      simp [pay,Branch.rate]
  intro A hA
  refine ae_of_all _ ?_
  rintro ⟨⟩
  rw [occ_fuel]
  have e := h.mild A hA
  rw [tsub_zero] at e
  exact e

end NoJump

theorem linear_from_f {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hγ : 1 / α ≤ γ ∧ γ < 1)
    (hj : α * γ = 1) (f : ℝ → ℝ) (hf : ∀ y, 0 ≤ f y)
    (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hc : HasCompactSupport f) :
    IsProbabilityMeasure NoJump.P ∧ NoJump.F.IsComplete NoJump.P ∧ NoJump.F.IsRightContinuous ∧
    ∃ μ : FiniteMeasure ℝ,
      μ.toMeasure = volume.withDensity (fun y => ENNReal.ofReal (f y)) ∧
      mass μ = (∫ y, f y) ∧
      ∃ W : Iterate.Family, GlobalLaw α 1 W ∧
      ∀ (ε L B : ℝ) (T : ℝ≥0), 0 < ε ∧ ε ≤ 1 → 1 + (∫ y, f y) < L → 0 < B →
        Outcome NoJump.P NoJump.F f μ (NoJump.V W μ) (NoJump.density W μ α B T)
          (fun _ => ⊤) (fun _ => []) α γ .linear ε L B T := by
  have hrc := NoJump.rc
  obtain ⟨μ,hμ,hm⟩ := Recovery.initial f hf hs hc
  obtain ⟨W,hw⟩ := absorbing_heat_step ha.1 ha.2 zero_le_one
  refine ⟨inferInstance,NoJump.complete,hrc,μ,hμ,hm,W,hw,?_⟩
  intro ε L B T he hL hB
  have hl : 1 + mass μ < L := by rwa [hm]
  obtain ⟨hraw,hmild⟩ := NoJump.actual ha hγ hj hw he hl hB T
  exact outcome_of_raw hraw hmild hf hs hc hμ

end G04.Dual
