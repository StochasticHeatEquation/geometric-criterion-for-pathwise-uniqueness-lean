import Unified.DotTakeover.G04GateR6
import Unified.DotTakeover.G04RateR5

open MeasureTheory Set Filter ProbabilityTheory Unified Unified.Stable
open SHEUnified.Group19.B50
open scoped NNReal ENNReal Topology
noncomputable section
namespace G04.Dual.Iterate
open Recovery Progress SourceR2 Weights
abbrev Space := FiniteMeasure ℝ
abbrev Family := Space → ℝ → ℝ → ℝ
def Joint (W : Family) := Measurable (fun p : Space × ℝ × ℝ => W p.1 p.2.1 p.2.2)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {j : Index} {α ε B L : ℝ} {T : ℝ≥0}
    {τ : Ω → WithTop ℝ≥0} {v : Paths.Field Ω} {W : Family}

theorem later (hτ : IsStoppingTime F τ) :
    MeasurableSet[F.predictable] {q : ℝ≥0 × Ω | τ q.2 < ↑q.1} := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hz : MeasurableSet {q : ℝ≥0 × Ω | 0 < q.1} :=
    measurableSet_lt measurable_const (SheTheorem.Picard.predictable_time (F:=F))
  convert hz.diff (SheTheorem.predictable_stochasticInterval hτ) using 1
  ext q
  simp only [mem_ofPred_eq,Set.mem_sdiff]
  exact ⟨fun h => ⟨WithTop.coe_lt_coe.mp (lt_of_le_of_lt bot_le h),fun hx => h.not_ge hx.2⟩,
    fun h => lt_of_not_ge (fun hn => h.2 ⟨h.1,hn⟩)⟩

open Classical in
def reveal {E : Type*} (τ : Ω → WithTop ℝ≥0) (Z : Ω → E) (d : E) (q : ℝ≥0 × Ω) :=
  if τ q.2 < (q.1:WithTop ℝ≥0) then Z q.2 else d

theorem reveal_pred {E : Type*} [MeasurableSpace E]
    (hτ : IsStoppingTime F τ) {Z : Ω → E} (hZ : Measurable[hτ.measurableSpace] Z) (d : E) :
    Measurable[F.predictable] (reveal τ Z d) := by
  classical
  intro A hA
  let ρ (ω : Ω) := if Z ω ∈ A then τ ω else ⊤
  have hρ : IsStoppingTime F ρ := by
    intro t
    convert (hZ hA).2 t using 1
    ext ω
    by_cases h : Z ω ∈ A
    · simp [ρ,h]
    simp [ρ,h]; exact (WithTop.coe_lt_top t).not_ge
  have eq : reveal τ Z d ⁻¹' A =
      {q : ℝ≥0 × Ω | ρ q.2 < ↑q.1} ∪
      ({q : ℝ≥0 × Ω | τ q.2 < ↑q.1}ᶜ ∩ { _z : ℝ≥0 × Ω | d ∈ A}) := by
    ext q
    simp only [mem_preimage,reveal,ρ,mem_union,mem_inter_iff,mem_compl_iff,mem_ofPred_eq]
    have htop : ¬(⊤:WithTop ℝ≥0) < ↑q.1 := not_top_lt
    split_ifs <;> tauto
  rw [eq]
  exact (later hρ).union ((later hτ).compl.inter (MeasurableSet.const _))

open Classical in
def finite (ν : Measure ℝ) : Space := if h : IsFiniteMeasure ν then ⟨ν,h⟩ else 0

theorem finite_meas : Measurable finite := by
  let a (ν : Measure ℝ) := if ν univ < ∞ then ν else (0:Measure ℝ)
  have h : Measurable a :=
    Measurable.ite (measurableSet_lt (Measure.measurable_coe MeasurableSet.univ)
      measurable_const) measurable_id measurable_const
  have hi (ν : Measure ℝ) : IsFiniteMeasure (a ν) := by
    unfold a
    split_ifs with hx
    · exact ⟨hx⟩
    infer_instance
  have eq : finite = fun ν => (⟨a ν,hi ν⟩ : Space) := by
    funext ν
    apply Subtype.ext
    by_cases hf : IsFiniteMeasure ν
    · simp [finite,hf,a,measure_lt_top]
    have hn : ¬ν univ < ∞ := fun h => hf ⟨h⟩
    simp [finite,hf,a,hn]
  rw [eq]
  exact h.subtype_mk

def post (j : Index) (α : ℝ) (v : Paths.Field Ω) (p : Domain Ω) : Space :=
  finite (Paths.densityMeasure (v p.1.1 p.1.2) +
    ENNReal.ofReal (shift j α (v p.1.1 p.1.2 p.2.1) p.2.2) • Measure.dirac p.2.1)

theorem density_meas (hv : Paths.PredictableField F.predictable v) :
    Measurable[F.predictable] (fun p : ℝ≥0 × Ω => Paths.densityMeasure (v p.1 p.2)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [Paths.densityMeasure,withDensity_apply _ hA]
  have hm : Measurable (fun q : (ℝ≥0 × Ω) × ℝ => v q.1.1 q.1.2 q.2) := hv
  exact (ENNReal.continuous_coe.measurable.comp hm).lintegral_prod_right'

theorem post_pred (j : Index) (α : ℝ) (hv : Paths.PredictableField F.predictable v) :
    Measurable[F.predictable.prod inferInstance] (post j α v) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  apply finite_meas.comp
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have hm : Measurable (fun q : (ℝ≥0 × Ω) × ℝ => v q.1.1 q.1.2 q.2) := hv
  have hr : Measurable (fun q : Domain Ω =>
      shift j α (v q.1.1 q.1.2 q.2.1) q.2.2) :=
    ((measurable_coe_nnreal_real.comp
      (hm.comp (measurable_fst.prodMk measurable_snd.fst))).pow_const _).mul measurable_snd.snd
  simp only [add_apply,smul_apply,smul_eq_mul]
  exact ((Measure.measurable_coe hS).comp ((density_meas hv).comp measurable_fst)).add
    (hr.ennreal_ofReal.mul ((Measure.measurable_coe hS).comp
      (Measure.measurable_dirac.comp measurable_snd.fst)))

def reset (W : Family) (L : ℝ) (v : Paths.Field Ω)
    (τ : Ω → WithTop ℝ≥0) (Z : Ω → Space) : Paths.Field Ω :=
  fun t ω y => if τ ω < ↑t then
    if mass (Z ω) < L then (W (Z ω) (t - ((τ ω).untopD 0:ℝ≥0) : ℝ) y).toNNReal else 0
    else v t ω y

theorem mass_meas : Measurable mass := by
  have eq : mass = fun ν => (ν.mass:ℝ) := by
    funext ν
    rw [mass,Measure.real_def,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]
  rw [eq]
  exact Clock.measurable_mass

theorem reset_pred (hW : Joint W) (L : ℝ)
    (hv : Paths.PredictableField F.predictable v)
    (hτ : IsStoppingTime F τ) {Z : Ω → Space} (hZ : Measurable[hτ.measurableSpace] Z) :
    Paths.PredictableField F.predictable (reset W L v τ Z) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let R := reveal τ Z (0:Space)
  let a := reveal τ (fun ω => (τ ω).untopD 0) 0
  have hr : Measurable R := reveal_pred hτ hZ _
  have ha : Measurable a := reveal_pred hτ (hτ.measurable.untopD 0) _
  have ht : Measurable (fun q : ℝ≥0 × Ω => q.1) := SheTheorem.Picard.predictable_time
  let g (q : (ℝ≥0 × Ω) × ℝ) := if τ q.1.2 < (q.1.1:WithTop ℝ≥0) then
      if mass (R q.1) < L then (W (R q.1) ((q.1.1:ℝ) - (a q.1:ℝ)) q.2).toNNReal else 0
    else v q.1.1 q.1.2 q.2
  have hg : Measurable g := by
    apply Measurable.ite (measurable_fst (later hτ)) _ hv
    apply Measurable.ite (measurableSet_lt ((mass_meas.comp hr).comp measurable_fst)
      measurable_const) _ measurable_const
    exact measurable_real_toNNReal.comp (Measurable.comp hW ((hr.comp measurable_fst).prodMk
      ((((measurable_coe_nnreal_real.comp ht).sub
        (measurable_coe_nnreal_real.comp ha)).comp measurable_fst).prodMk measurable_snd)))
  have eq : (fun q : (ℝ≥0 × Ω) × ℝ => reset W L v τ Z q.1.1 q.1.2 q.2) = g := by
    funext q
    unfold reset g R a reveal
    split_ifs <;> rfl
  change Measurable (fun q : (ℝ≥0 × Ω) × ℝ => reset W L v τ Z q.1.1 q.1.2 q.2)
  rwa [eq]

structure Stage (Ω : Type*) where
  r : Ω → WithTop ℝ≥0
  u : Paths.Field Ω

variable {x : Stage Ω}

def fresh (j : Index) (α ε B : ℝ) (T : ℝ≥0) (x : Stage Ω) : Set (Ω × Point) :=
  {z | (z ∈ pool j α ε B T x.u) ∧ x.r z.1 < ↑z.2.1}

def valid (F : Filtration ℝ≥0 m) (x : Stage Ω) :=
  IsStoppingTime F x.r ∧ Paths.PredictableField F.predictable x.u

variable [F.IsRightContinuous] [F.IsComplete P] (D : MarkedPRM j P F)

theorem fresh_pred (hx : valid F x) :
    Shift.predSet F (fresh j α ε B T x) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hs : IsStoppingTime F (cap T α x.u B) :=
    first_stop (fun t => MeasurableSet.const _) hx.2
  have hm : MarkedPredictable F ((pool j α ε B T x.u).indicator (fun _ => (1:ℝ))) :=
    pred hx.2 hs measurableSet_Ici
  have hp : Shift.predSet F (pool j α ε B T x.u) := by
    unfold Shift.predSet
    let U := pool j α ε B T x.u
    have eq : {p : Domain Ω | (p.1.2,p.1.1,p.2) ∈ U} =
        (fun p : Domain Ω => U.indicator (fun _ => (1:ℝ)) (p.1.2,p.1.1,p.2)) ⁻¹' {1} := by
      ext p; by_cases h : (p.1.2,p.1.1,p.2) ∈ U <;> simp [h]
    rw [eq]
    exact hm (measurableSet_singleton _)
  exact MeasurableSet.inter hp (measurable_fst (later hx.1))

omit [F.IsComplete P] in
theorem fresh_fin (ha : 0 < α) (he : 0 < ε) (hx : valid F x) (B : ℝ) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, D.N ω (Prod.mk ω ⁻¹' fresh j α ε B T x) ≠ ∞ := by
  have h := finite_count D ha he hx.2
    (show IsStoppingTime F (fun _ => (⊤:WithTop ℝ≥0)) from fun _ => MeasurableSet.const _)
    T B measurableSet_Ici (Subset.refl _)
  filter_upwards [h.2.2.2] with ω hω
  exact ne_top_of_le_ne_top hω.ne (measure_mono (fun _ hp => hp.1))

def advance (D : MarkedPRM j P F) (W : Family) (α ε L B : ℝ) (T : ℝ≥0)
    (x : Stage Ω) : Stage Ω :=
  let U := fresh j α ε B T x
  let τ := Gate.next D U
  let Z := Gate.read D U (post j α x.u) 0
  ⟨τ,reset W L x.u τ Z⟩

theorem advance_valid (ha : 0 < α) (he : 0 < ε) (hW : Joint W) (hx : valid F x) :
    valid F (advance D W α ε L B T x) := by
  have hu := fresh_pred (j:=j) (α:=α) (ε:=ε) (B:=B) (T:=T) hx
  have hf := fresh_fin D ha he hx B T
  have ht := Gate.next_stop D hu hf
  exact ⟨ht, reset_pred hW L hx.2 ht (Gate.read_meas D hu (fun _ h => h.1.1.1)
    hf (post_pred j α hx.2) 0 T (fun _ h => h.1.1.2.trans (min_le_left _ _)))⟩

structure Data where
  W : Family
  α : ℝ
  ε : ℝ
  L : ℝ
  B : ℝ
  T : ℝ≥0
  μ : Space

namespace Data
variable (b : Data)

def good : Prop := 0 < b.α ∧ 0 < b.ε ∧ Joint b.W

def run (D : MarkedPRM j P F) : ℕ → Stage Ω
  | 0 => ⟨fun _ => 0, fun s _ y => (b.W b.μ s y).toNNReal⟩
  | n+1 => advance D b.W b.α b.ε b.L b.B b.T (run D n)

def U (D : MarkedPRM j P F) (n : ℕ) :=
  fresh j b.α b.ε b.B b.T (b.run D n)

def choice (D : MarkedPRM j P F) (n : ℕ) := Gate.pick D (b.U D n)

def stageField (D : MarkedPRM j P F) (n : ℕ) := (b.run D n).u

theorem valid_run (hb : b.good) (n : ℕ) : valid F (b.run D n) := by
  induction n with
  | zero =>
    refine ⟨isStoppingTime_const F 0,?_⟩
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have ht : Measurable (fun q : (ℝ≥0 × Ω) × ℝ => (q.1.1:ℝ)) :=
      measurable_coe_nnreal_real.comp (SheTheorem.Picard.predictable_time.comp measurable_fst)
    exact measurable_real_toNNReal.comp (Measurable.comp hb.2.2
      (measurable_const.prodMk (ht.prodMk measurable_snd)))
  | succ n ih => exact advance_valid D hb.1 hb.2.1 hb.2.2 ih

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem next_eq (n : ℕ) (ω : Ω) :
    (b.run D (n+1)).r ω = (b.choice D n ω).map Prod.fst := rfl

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem frozen {n : ℕ} {ω : Ω} {p : Point} (hp : b.choice D n ω = some p) :
    SameTo (b.stageField D n) (b.stageField D (n+1)) ω p.1 := by
  intro s _ hs y
  have he : (b.run D (n+1)).r ω = (p.1:WithTop ℝ≥0) := by rw [next_eq,hp]; rfl
  have hn : ¬ (b.run D (n+1)).r ω < (s:WithTop ℝ≥0) := by
    rw [he]; exact (WithTop.coe_le_coe.mpr hs).not_gt
  exact (ite_eq_right hn).symm

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem chosen {n : ℕ} {ω : Ω} {p : Point} (hp : b.choice D n ω = some p) :
    Gate.earliest D (b.U D n) ω p :=
  Gate.pick_some D hp

theorem exits (hb : b.good) : ∀ᵐ ω ∂P, ∃ n, b.choice D n ω = none := by
  have hw (n : ℕ) : Paths.PredictableField F.predictable (b.stageField D n) :=
    (b.valid_run D hb n).2
  filter_upwards [no_infinite D hb.1 hb.2.1 hw b.B b.T] with ω hω
  by_contra h
  have hx (n : ℕ) : ∃ p, b.choice D n ω = some p := by
    cases e : b.choice D n ω with
    | none => exact (h ⟨n,e⟩).elim
    | some p => exact ⟨p,rfl⟩
  choose p hp using hx
  have hi (n : ℕ) := b.chosen D (hp n)
  apply hω
  refine ⟨p,strictMono_nat_of_lt_succ ?_,fun n => (hi n).1.1.1,
    fun n => (hi n).1.2,fun n => b.frozen D (hp n)⟩
  intro n
  have ht : (b.run D (n+1)).r ω < ((p (n+1)).1:WithTop ℝ≥0) := (hi (n+1)).1.1.2
  rw [next_eq,hp] at ht
  exact WithTop.coe_lt_coe.mp ht

end Data
end G04.Dual.Iterate
