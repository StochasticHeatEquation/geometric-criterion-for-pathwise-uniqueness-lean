import Unified.DotTakeover.Zoom.Record
import Unified.Local16.StrongEveryActual

/- Use the actual record of the shifted input. At time zero its whole
   record is independent of the complete initial filtration. In particular
   no assumption of left continuity of the given filtration is needed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified SheTheorem
open Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Physical (FM powerIndex focus focus_meas Law)
open G23.JointLaw (whiteRecord WhiteData MarkedData cell)
open Group17.StableArray
open scoped NNReal ENNReal
namespace Unified.DotTakeover.Zoom
universe v
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard

section
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

theorem white_record_zero (W : WhiteNoise P F) :
    Indep (F 0) (MeasurableSpace.comap (whiteRecord W) inferInstance) P := by
  let A (i : Sheet .all) := (cell i).rectangle (startQ i.val) (stopQ i.val)
  have hi (i) : Measurable[futureNoise W.value 0] (W.value (A i)) := by
    have ha (p) (hp : p ∈ (A i).carrier) : ((0:ℝ≥0):ℝ) < p.1 :=
      lt_of_le_of_lt (NNReal.coe_le_coe.mpr (show 0 ≤ startQ i.val from zero_le)) hp.1.1
    exact Measurable.of_comap_le (le_iSup
      (fun B : {B : NoiseSet // ∀ p ∈ B.carrier, ((0:ℝ≥0):ℝ) < p.1} =>
        MeasurableSpace.comap (W.value B.val) inferInstance) ⟨A i,ha⟩)
  have h : Measurable[futureNoise W.value 0] (whiteRecord W) := by
    let := futureNoise W.value 0
    exact measurable_pi_iff.mpr fun i => (hi i).const_mul (Real.sqrt 2)
  exact indep_of_indep_of_le_right (W.future 0) h.comap_le

theorem marked_record_zero {δ : Stable.Index} (D : Stable.MarkedPRM δ P F) :
    Indep (F 0) (MeasurableSpace.comap (fullArray D .all) inferInstance) P := by
  have e (i : Address .all) : shiftedWindow δ 0 i = asWindow δ i := by
    simp [shiftedWindow,asWindow,shiftedRect,rect]
  have eq : fullArray D .all = futureArray D 0 := by
    funext w
    simp only [fullArray,futureArray,e,zero_add]
    rfl
  rw [eq]
  have hi := future_indep D 0 le_rfl
  simp only [Rat.cast_zero,Real.toNNReal_zero] at hi
  apply indep_of_indep_of_le_right hi
  exact (futureArray_meas_eval D 0 (c:=.future 0)
    (fun t ht => by change (↑(0:ℚ):ℝ) < (t:ℝ); simpa using NNReal.coe_lt_coe.mpr ht)).comap_le

theorem shift_initial (F : Filtration ℝ≥0 m) (r : ℝ≥0) :
    Shift.filtration (τ:=fun _ => r) (at_stop F r) 0 = F r := by
  simpa only [add_zero] using Shift.const F r 0

theorem read_box {E : Type*} [MeasurableSpace E] {f : Reader E} (hf : Measurable f)
    {N : Ω → E} (hn : Measurable N) {X : Paths.Process Ω} (hx : Adapted F X)
    (R t : ℝ≥0) (ind : Indep (F R) (MeasurableSpace.comap N inferInstance) P)
    (agree : ∀ᵐ w ∂P, X (R+t) w = (f (X R w,N w)).val t)
    {b k L p : ℝ} (hp : 0 ≤ p)
    (row : ∀ ν ∈ Local18.box L,
      p ≤ P.real {w | focus b k 0 ((f (ν,N w)).val t) ∈ Local18.box L}) :
    ∀ᵐ w ∂P.restrict {w | X R w ∈ Local18.box L},
      p ≤ (P[flag {w | focus b k 0 (X (R+t) w) ∈ Local18.box L} | F R]) w := by
  let D := {u : FM × E | focus b k 0 ((f u).val t) ∈ Local18.box L}
  have md : MeasurableSet D :=
    ((focus_meas b k 0).comp ((measurable_pi_apply t).comp
      (measurable_subtypeVal.comp hf))) (box_meas L)
  have mg : MeasurableSet {w | focus b k 0 (X (R+t) w) ∈ Local18.box L} :=
    ((focus_meas b k 0).comp ((hx _).mono (F.le _) le_rfl)) (box_meas L)
  refine record_ce (F.le R) (hx R) hn ind (box_meas L) md hp row mg ?_
  filter_upwards [agree] with w hw
  simp only [D,mem_ofPred_eq,hw]
end

/-- Input supplied by the ambient deterministic-start form of L02.
    The thresholds precede the initial state and the ambient sample space. -/
def AmbientBox (Q : Law) (α γ r : ℝ) : Prop :=
  let k := powerIndex α γ
  ∀ b L ε : ℝ, b ∈ Ioo (0:ℝ) 1 → 0 < L → 0 < ε → Entry Q k b L ε r →
    ∃ ξ R₀ : ℝ, 0 < ξ ∧ 0 < R₀ ∧
    ∀ B : Fixed α, B.ξ ≤ ξ → Icc (-R₀) R₀ ⊆ B.A →
    ∀ ν ∈ Local18.box L, ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {d : ClockRoot.Driver P F α} {X : Paths.Process Ω} {u : Paths.Field Ω},
      SchemePath d B.scheme γ ν X u →
        4*b^r ≤ P.real {z | focus b k 0 (X (1-b).toNNReal z) ∈ Local18.box L}

set_option maxHeartbeats 250000 in
theorem box_at_of_ambient {Q : Law} {α γ r : ℝ} (ha : RootAux.Admissible α γ)
    (unit : AmbientBox.{v} Q α γ r) : BoxAt.{v} Q α γ r := by
  unfold BoxAt
  intro k b L ε hb hl he entry
  obtain ⟨ξ,R₀,hξ,hR,rows⟩ := unit b L ε hb hl he entry
  refine ⟨ξ,R₀,hξ,hR,?_⟩
  intro Ω m P ip F fr fc d μ X u B small wide sol R
  have hp : 0 ≤ 4*b^r := by have := hb.1; positivity
  have hx := adapted (B:=B) sol
  cases d with
  | white W =>
    obtain ⟨ρ,hρ,K,hK,f,hf,_,paths⟩ := white_on_every_input.{v} B ha
    let V := Shift.randomWhite W (τ:=fun _ => R) (at_stop F R)
    have ind := white_record_zero V
    rw [shift_initial F R] at ind
    have restart := ((((paths W).2 μ).2.2.2.1 (Y:=X) (v:=u) sol).2 R)
    refine read_box (b:=b) (k:=k) (L:=L) (P:=P) (F:=F) (f:=f) (N:=whiteRecord V) hf.measurable (paths V).1.measurable hx R (1-b).toNNReal ind ?_ hp ?_
    · filter_upwards [restart,white_record_shift W R] with w hw eq
      rw [show whiteRecord V w = futureWhite W R w from eq]
      exact hw _
    intro ν hν
    exact rows B small wide ν hν (P:=P) (d:=.white V) (X:=track (onInput f ν (whiteRecord V))) (u:=SHEUnified.Group22.PathReader.leftDensity _) (((paths V).2 ν).1)
  | marked D =>
    rename_i δ
    obtain ⟨ρ,hρ,K,hK,f,hf,_,paths⟩ := marked_on_every_input.{v} δ B ha
    let J := Shift.randomPRM D (τ:=fun _ => R) (at_stop F R)
    have ind := marked_record_zero J
    rw [shift_initial F R] at ind
    have restart := ((((paths D).2 μ).2.2.2.1 (Y:=X) (v:=u) sol).2 R)
    refine read_box (b:=b) (k:=k) (L:=L) (P:=P) (F:=F) (f:=f) (N:=fullArray J .all) hf.measurable (paths J).1.measurable hx R (1-b).toNNReal ind ?_ hp ?_
    · filter_upwards [restart,marked_record_shift D R] with w hw eq
      rw [show fullArray J .all w = futureArray D R w from eq]
      exact hw _
    intro ν hν
    exact rows B small wide ν hν (P:=P) (d:=.marked J) (X:=track (onInput f ν (fullArray J .all))) (u:=SHEUnified.Group22.PathReader.leftDensity _) (((paths J).2 ν).1)

end Unified.DotTakeover.Zoom
