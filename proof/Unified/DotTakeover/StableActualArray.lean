import Actual.Increments
import Unified.DotTakeover.StableFullArray
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Group17.StableArray
open SHEClosed.Actual.Limit SheTheorem Stable
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {α : Index} (D : MarkedPRM α P F)

/-- The tiles in Actual.Increments are literal rational channels. -/
def edgeQ (n : ℕ) (i : ℤ) : ℚ := (i : ℚ) / ((n:ℚ) + 1)

lemma edgeQ_eq (n : ℕ) (i : ℤ) : (edgeQ n i:ℝ) = edge n i := by
  simp [edgeQ,edge]

lemma edgeQ_lt (n : ℕ) (i : ℤ) : edgeQ n i < edgeQ n (i+1) := by
  have h : (edgeQ n i:ℝ) < edgeQ n (i+1) := by
    rw [edgeQ_eq,edgeQ_eq]
    exact edge_mono n (lt_add_one _)
  exact_mod_cast h

def tileSheet (n : ℕ) (p : Node) (hp : 2 ≤ p.1) : Sheet .all :=
  ⟨((edgeQ n p.1,edgeQ n (p.1+1)),(edgeQ n p.2,edgeQ n (p.2+1))),
    show 0 ≤ edgeQ n p.1 from div_nonneg (by exact_mod_cast (show 0 ≤ p.1 by omega))
      (by positivity),edgeQ_lt _ _,edgeQ_lt _ _,subset_univ _⟩

omit mΩ in
theorem atom_eq_box (n : ℕ) (p : Node) (hp : 2 ≤ p.1) :
    atom positive n p (fun _ : Ω => 1) =
      (fun z : Ω × Point => boxMark (start n p) (stop n p)
        (edge n p.2) (edge n (p.2+1)) z.2) := by
  funext z
  simp only [atom,lift,tile,positive,boxMark,indicator,mem_prod,mem_Ioc,mem_Ioi,
    ← NNReal.coe_lt_coe,← NNReal.coe_le_coe,start_eq hp,stop_eq hp]
  by_cases ht : (edge n p.1 < (z.2.1:ℝ) ∧ (z.2.1:ℝ) ≤ edge n (p.1+1)) <;>
    by_cases hx : edge n p.2 < z.2.2.1 ∧ z.2.2.1 ≤ edge n (p.2+1) <;>
    by_cases hz : 0 < z.2.2.2 <;> simp [ht,hx,hz,le_of_not_gt]
  exact hz.le

theorem record_meas {idx : Record} {A : Ω → ArrayR} (ha : StableRecord D idx A)
    {c : Side} (n : ℕ) (p : Node) (hp : 2 ≤ p.1) (hs : Ioc (start n p) (stop n p) ⊆ times c) :
    Measurable[evaluations D c] (fun ω => A ω (idx n p)) := by
  obtain ⟨I,hI,he⟩ := ha n p hp
  rw [atom_eq_box n p hp] at hI
  exact meas_congr (P := P) le_sup_right (compensated_box_meas D hs
    (x := edge n p.2) (y := edge n (p.2+1)) (I := I) hI (stop n p)) he

theorem record_eq_channel [F.IsComplete P] {idx : Record} {A : Ω → ArrayR}
    (ha : StableRecord D idx A) (n : ℕ) (p : Node) (hp : 2 ≤ p.1) :
    ∀ᵐ ω ∂P, A ω (idx n p) = (fullArray D .all ω).1 (tileSheet n p hp) := by
  obtain ⟨I,hI,he⟩ := ha n p hp
  rw [atom_eq_box n p hp] at hI
  have hu := hI.unique (exists_box D (start n p) (stop n p)
    (edge n p.2) (edge n (p.2+1))).choose_spec
  filter_upwards [he,hu] with ω hw hv
  simp only [fullArray,tileSheet,startQ,stopQ,edgeQ_eq]
  exact hw.symm.trans (hv _)

/-- This projection is independent of the probability space and the driver. -/
def tileProjection (x : Data .all) : ArrayR :=
  coordinates (fun n p y => if hp : 2 ≤ p.1 then y.1 (tileSheet n p hp) else 0) x

theorem tileProjection_meas : Measurable tileProjection := by
  apply Measurable.of_eval
  intro i
  unfold tileProjection coordinates
  cases Encodable.decode (α := ℕ × Node) i with
  | none => exact measurable_const
  | some z =>
    rcases z with ⟨n,p⟩
    by_cases hp : 2 ≤ p.1
    · simp only [hp,ite_true,dite_true]
      exact (measurable_pi_apply (tileSheet n p hp)).comp measurable_fst
    · simp only [hp,ite_false]
      exact measurable_const

theorem stable_eq_projection [F.IsComplete P] [F.IsRightContinuous] :
    stable D =ᵐ[P] tileProjection ∘ fullArray D .all := by
  have hc : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ p : Node, ∀ hp : 2 ≤ p.1,
      stable D ω (address n p) = (fullArray D .all ω).1 (tileSheet n p hp) :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun p => ae_all_iff.mpr fun hp =>
      record_eq_channel D (stable_record D) n p hp
  filter_upwards [hc] with ω hω
  funext i
  simp only [Function.comp_apply,stable,tileProjection,coordinates]
  cases Encodable.decode (α := ℕ × Node) i with
  | none => rfl
  | some z =>
    rcases z with ⟨n,p⟩
    by_cases hp : 2 ≤ p.1
    · have he := hω n p hp
      rw [stable,coordinate_at _ ω hp] at he
      simpa only [hp,ite_true,dite_true] using he
    · simp only [hp,ite_false]

theorem stable_meas_eval [F.IsComplete P] [F.IsRightContinuous] :
    Measurable[evaluations D .all] (stable D) :=
  meas_congr (P := P) le_sup_right
    (tileProjection_meas.comp (fullArray_meas_eval D .all)) (stable_eq_projection D).symm

/-- Adding the actual count channel to the pre-existing stable tile record
gives exactly the full completed field even though the tiles omit rectangles. -/
theorem stable_with_counts [F.IsComplete P] [F.IsRightContinuous] :
    evaluations D .all =
      MeasurableSpace.comap (fun ω => (stable D ω,countArray D .all ω)) inferInstance ⊔
        nulls P := by
  refine le_antisymm ?_ (sup_le ((stable_meas_eval D).prodMk
    (countArray_meas_eval D .all)).comap_le le_sup_right)
  rw [evaluations_eq_arrayField D .all]
  have h : Measurable[MeasurableSpace.comap
      (fun ω => (stable D ω,countArray D .all ω)) inferInstance]
      (fun ω => (stable D ω,countArray D .all ω)) := Measurable.of_comap_le le_rfl
  exact sup_le_sup (measurable_snd.comp h).comap_le le_rfl

end Group17.StableArray

#print axioms Group17.StableArray.atom_eq_box
#print axioms Group17.StableArray.record_meas
#print axioms Group17.StableArray.record_eq_channel
#print axioms Group17.StableArray.tileProjection_meas
#print axioms Group17.StableArray.stable_eq_projection
#print axioms Group17.StableArray.stable_meas_eval
#print axioms Group17.StableArray.stable_with_counts
