import Actual.RawMeas
import Unified.DotTakeover.StableActualArray
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.PathSpace.Group08
open Limit Driven Stable SheTheorem Group17.StableArray

/- The first channel is the entire rational sheet, not just the staggered grid.
The second is the entire positive-mark count channel of the same driver.
The choice of natural numbers for the two channels is fixed once for all. -/
abbrev Sheets := Sheet .all → ℝ
abbrev Counts := Address .all → ℝ
abbrev JointData := Data .all
abbrev Channel := Sheet .all ⊕ Address .all

def slot : Channel → ℕ := (Countable.exists_injective_nat Channel).choose
theorem slot_inj : Function.Injective slot :=
  (Countable.exists_injective_nat Channel).choose_spec

def pack (d : JointData) : ArrayR := Function.extend slot (Sum.elim d.1 d.2) 0
def unpack (a : ArrayR) : JointData :=
  (fun i => a (slot (.inl i)), fun j => a (slot (.inr j)))
def packWhite (d : Sheets) : ArrayR := pack (d,0)

theorem pack_slot (d : JointData) (c : Channel) :
    pack d (slot c) = Sum.elim d.1 d.2 c :=
  slot_inj.extend_apply _ _ _

theorem unpack_pack (d : JointData) : unpack (pack d) = d := by
  apply Prod.ext
  · exact funext fun i => pack_slot d (.inl i)
  · exact funext fun j => pack_slot d (.inr j)

theorem sheet_unpack (d : Sheets) : (unpack (packWhite d)).1 = d :=
  congrArg Prod.fst (unpack_pack (d,0))

theorem pack_cont : Continuous pack := by
  apply continuous_pi
  intro n
  by_cases hn : ∃ c, slot c = n
  · obtain ⟨c,rfl⟩ := hn
    simp only [pack_slot]
    cases c with
    | inl i => exact (continuous_apply i).comp continuous_fst
    | inr i => exact (continuous_apply i).comp continuous_snd
  simp only [pack,Function.extend_apply' _ _ _ hn]
  exact continuous_const

theorem packWhite_cont : Continuous packWhite :=
  pack_cont.comp (continuous_id.prodMk continuous_const)

theorem unpack_cont : Continuous unpack :=
  (continuous_pi fun i => continuous_apply (slot (.inl i))).prodMk
    (continuous_pi fun j => continuous_apply (slot (.inr j)))

def gridIndex : Record := fun n p =>
  if hp : 2 ≤ p.1 then slot (.inl (tileSheet n p hp)) else 0

theorem grid_eval (d : JointData) (n : ℕ) (p : Node) (hp : 2 ≤ p.1) :
    pack d (gridIndex n p) = d.1 (tileSheet n p hp) := by
  rw [gridIndex,dite_eq_left hp]
  exact pack_slot d (.inl _)

theorem tileProjection_cont : Continuous tileProjection := by
  apply continuous_pi
  intro i
  unfold tileProjection coordinates
  cases Encodable.decode (α := ℕ × Node) i with
  | none => exact continuous_const
  | some z =>
    rcases z with ⟨n,p⟩
    by_cases hp : 2 ≤ p.1
    · simp only [hp,ite_true,dite_true]
      exact (continuous_apply (tileSheet n p hp)).comp continuous_fst
    · simp only [hp,ite_false]
      exact continuous_const

def rationalTest (i : Sheet .all) : Test :=
  (Ioc (startQ i.1) (stopQ i.1) ×ˢ Ioc (i.1.2.1 : ℝ) (i.1.2.2 : ℝ)).indicator (fun _ => 1)

def rationalCell (i : Sheet .all) : SpatialCell :=
  ⟨Ioc (i.1.2.1 : ℝ) (i.1.2.2 : ℝ),measurableSet_Ioc,by simp [Real.volume_Ioc]⟩

theorem rationalTest_tile (n : ℕ) (p : Node) (hp : 2 ≤ p.1) :
    rationalTest (tileSheet n p hp) = Limit.rect n p := by
  funext z
  simp only [rationalTest,tileSheet,startQ,stopQ,edgeQ_eq,Limit.rect,indicator,
    mem_prod, tile_eq hp,cell,Limit.start,stop]

theorem rationalCell_tile (n : ℕ) (p : Node) (hp : 2 ≤ p.1) :
    (rationalCell (tileSheet n p hp)).rectangle (startQ (tileSheet n p hp).1)
      (stopQ (tileSheet n p hp).1) = (cell n p).rectangle (Limit.start n p) (stop n p) := by
  simp only [rationalCell,tileSheet,startQ,stopQ,edgeQ_eq,cell,Limit.start,stop]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {α : Index} {k : ℕ}

/-- The actual finite ordinary Poisson integral minus its compensator.
The same map applies to the atomic and the truncated layer. -/
def finiteSheet (B : MarkedPRM α P F) (L : Layer α k) (ω : Ω) : Sheets :=
  fun i => finiteNoise (Driven.observed B L) (select L (intensity α))
    (fun _ z => max z.2.2 0) (rationalTest i) ω

def whiteSheet (W : WhiteNoise P F) (ω : Ω) : Sheets :=
  fun i => Real.sqrt 2 * W.value
    ((rationalCell i).rectangle (startQ i.1) (stopQ i.1)) ω

def finiteData (B : MarkedPRM α P F) (hk : 0 < k) (ω : Ω) : JointData :=
  (finiteSheet B (truncated α hk) ω,countArray B .all ω)

theorem finiteSheet_meas (B : MarkedPRM α P F) (L : Layer α k) :
    Measurable (finiteSheet B L) := by
  apply measurable_pi_iff.mpr
  intro i
  let κ : ProbabilityTheory.Kernel Ω Point :=
    ⟨Driven.observed B L,Measure.measurable_of_measurable_coe _ (fun _ hs => projected_eval B L hs)⟩
  have hi : Measurable (rationalTest i) :=
    measurable_const.indicator (measurableSet_Ioc.prod measurableSet_Ioc)
  have hm : Measurable (fun z : Point => rationalTest i (z.1,z.2.1) * max z.2.2 0) :=
    (hi.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      ((measurable_snd.comp measurable_snd).max measurable_const)
  exact (hm.stronglyMeasurable.integral_kernel (κ := κ)).measurable.sub measurable_const

theorem whiteSheet_meas (W : WhiteNoise P F) : Measurable (whiteSheet W) :=
  measurable_pi_iff.mpr fun _ => measurable_const.mul (W.measurable _)

theorem finiteData_meas (B : MarkedPRM α P F) (hk : 0 < k) :
    Measurable (finiteData B hk) :=
  (finiteSheet_meas B _).prodMk (countArray_meas B .all)

theorem finite_tile (B : MarkedPRM α P F) (L : Layer α k)
    (n : ℕ) (p : Node) (hp : 2 ≤ p.1) (ω : Ω) :
    finiteSheet B L ω (tileSheet n p hp) =
      Limit.trace (Driven.observed B L) (select L (intensity α)) n p ω := by
  rw [finiteSheet,rationalTest_tile]
  rfl

theorem finite_record (B : MarkedPRM α P F) (L : Layer α k) (C : Ω → Counts) :
    Recorded P gridIndex (fun ω => pack (finiteSheet B L ω, C ω)) (Driven.observed B L)
      (select L (intensity α)) := by
  intro n p hp
  filter_upwards with ω
  rw [grid_eval _ n p hp]
  exact (finite_tile B L n p hp ω).symm

theorem white_record_full (W : WhiteNoise P F) :
    WhiteRecord W gridIndex (packWhite ∘ whiteSheet W) := by
  intro n p hp
  filter_upwards with ω
  simp only [Function.comp_apply,packWhite,grid_eval _ n p hp,whiteSheet,rationalCell_tile]

theorem stable_record_full [F.IsComplete P] [F.IsRightContinuous] (D : MarkedPRM α P F) :
    StableRecord D gridIndex (pack ∘ fullArray D .all) := by
  intro n p hp
  obtain ⟨I,hI,he⟩ := stable_record D n p hp
  refine ⟨I,hI,?_⟩
  filter_upwards [he, record_eq_channel D (stable_record D) n p hp] with ω hω hω'
  rw [Function.comp_apply,grid_eval _ n p hp]
  exact hω.trans hω'


/-- Equality with the pre-existing staggered grid is pointwise. No count
coordinates are used in this projection. -/
theorem finite_projection (B : MarkedPRM α P F) (L : Layer α k)
    (C : Ω → Counts) (ω : Ω) :
    tileProjection (finiteSheet B L ω,C ω) = Limit.raw B L ω := by
  funext j
  simp only [tileProjection,Limit.raw,coordinates]
  cases Encodable.decode (α := ℕ × Node) j with
  | none => rfl
  | some z =>
    rcases z with ⟨n,p⟩
    by_cases hp : 2 ≤ p.1
    · simp only [hp,ite_true,dite_true,finite_tile]
    · simp only [hp,ite_false]

theorem white_projection (W : WhiteNoise P F) (ω : Ω) :
    tileProjection (whiteSheet W ω,0) = white W ω := by
  funext j
  simp only [tileProjection,white,coordinates]
  cases Encodable.decode (α := ℕ × Node) j with
  | none => rfl
  | some z =>
    rcases z with ⟨n,p⟩
    by_cases hp : 2 ≤ p.1
    · simp only [hp,ite_true,dite_true,whiteSheet,rationalCell_tile]
    · simp only [hp,ite_false]

/-- Raw real evaluations of the original counting measure, on all addresses.
No per-coordinate version choice survives into the law. -/
def pointCounts (N : Measure Point) : Counts :=
  fun i => (N (Group17.StableArray.rect i.1.1 i.1.2)).toReal

theorem count_versions (B : MarkedPRM α P F) :
    (fun ω => pointCounts (B.N ω)) =ᵐ[P] countArray B .all := by
  filter_upwards [ae_all_iff.mpr (fun i : Address .all => B.version (asWindow α i))] with ω hw
  funext i
  change ((B.N ω) (asWindow α i).carrier).toReal = (B.count (asWindow α i) ω : ℝ)
  rw [hw i, ENNReal.toReal_natCast]

/-- If the finite-scheme convention counts only retained marks, the same
boxes have the same count eventually, even for a sequence of different spaces.
No assertion of a single truncation level covering infinitely many boxes. -/
theorem count_eventually {k : ℕ → ℕ} (hp : ∀ n, 0 < k n)
    (hk : Tendsto k atTop atTop) (α : Index) (i : Address .all) :
    ∀ᶠ n in atTop, ∀ N : Measure Point,
      pointCounts (select (truncated α (hp n)) N) i = pointCounts N i := by
  have hl : 0 < (i.1.1.2.2 : ℝ) := by exact_mod_cast i.property.2.1
  have hreal : Tendsto (fun n => (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  filter_upwards [hreal.eventually (eventually_ge_atTop (1/(i.1.1.2.2:ℝ))),
    hreal.eventually (eventually_ge_atTop (i.1.2.2.2:ℝ))] with n hn hu
  intro N
  have hn' : 1 / (k n:ℝ) ≤ (i.1.1.2.2:ℝ) := by
    exact (div_le_iff₀ (by exact_mod_cast hp n : 0 < (k n:ℝ))).mpr
      (by rw [mul_comm]; exact (div_le_iff₀ hl).mp hn)
  let R := Group17.StableArray.rect i.1.1 i.1.2
  have hR : MeasurableSet R := Group17.StableArray.rect_meas _ _
  have sub : R ⊆ markSet (truncated α (hp n)) := by
    intro z hz
    exact ⟨mem_univ _,mem_univ _,hn'.trans hz.2.2.1.le,hz.2.2.2.trans hu⟩
  change ((select (truncated α (hp n)) N) R).toReal = (N R).toReal
  rw [select,Measure.map_apply (relabel_meas _) hR,
    Measure.restrict_apply (relabel_meas _ hR)]
  change (N (R ∩ markSet (truncated α (hp n)))).toReal = (N R).toReal
  rw [inter_eq_left.mpr sub]

end SHEClosed.Actual.PathSpace.Group08

#print axioms SHEClosed.Actual.PathSpace.Group08.finite_record
#print axioms SHEClosed.Actual.PathSpace.Group08.white_record_full
#print axioms SHEClosed.Actual.PathSpace.Group08.stable_record_full
#print axioms SHEClosed.Actual.PathSpace.Group08.count_eventually
#print axioms SHEClosed.Actual.PathSpace.Group08.finite_projection
#print axioms SHEClosed.Actual.PathSpace.Group08.tileProjection_cont
#print axioms SHEClosed.Actual.PathSpace.Group08.finiteData_meas
#print axioms SHEClosed.Actual.PathSpace.Group08.count_versions
#print axioms SHEClosed.Actual.PathSpace.Group08.unpack_pack
