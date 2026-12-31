import Unified.Theory05.NoiseRead

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}
namespace Noise
variable [IsProbabilityMeasure P]


variable (W : WhiteNoise P F) {Q : Measure Ω} [IsProbabilityMeasure Q] (V : WhiteNoise Q F)
  {K : Field Ω} (D : SpatialCell) {s t : ℝ≥0} {η : Ω → ℝ}

omit m in
theorem in_time (r : ℝ) : r.toNNReal ∈ Ioc s t ↔ r ∈ Ioc (s:ℝ) (t:ℝ) := by
  simp only [mem_Ioc,← not_le,Real.toNNReal_le_iff_le_coe]

omit m in
theorem read_cell (s t : ℝ≥0) (η : Ω → ℝ) (ω : Ω) (z : ℝ × ℝ) :
    readAt (D.field s t η) ω z =
      (D.rectangle s t).carrier.indicator (fun _ => η ω) z := by
  unfold readAt SpatialCell.field
  by_cases hx : z.2 ∈ D.carrier <;> by_cases ht : z.1 ∈ Ioc (s:ℝ) (t:ℝ) <;>
    simp only [in_time,SpatialCell.rectangle,indicator,mem_prod,ht,hx] <;> simp

theorem block_shift (hv : V.value = value W K) (s t : ℝ≥0) (η : Ω → ℝ) (ω : Ω) :
    blockIntegral V D s t η ω = blockIntegral W D s t η ω -
      ∫ z, readAt (D.field s t η) ω z * readAt K ω z := by
  rw [blockIntegral,blockIntegral,hv,value,mul_sub,action,← integral_const_mul,
    ← integral_indicator (D.rectangle s t).measurable]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    simp only [read_cell]
    by_cases hz : z ∈ (D.rectangle s t).carrier <;> simp [hz]

def cellRep (hst : s ≤ t) (hη : Measurable[F s] η) (h : MemLp η 2 P) : GridRep P F :=
  let G : ElementaryGrid 1 := ⟨fun _ => s,fun _ => t,fun _ => hst,by
    intro i j hij
    exact False.elim ((lt_irrefl i) (Subsingleton.elim j i ▸ hij))⟩
  ⟨1,G,fun _ => ⟨1,fun _ => D,fun _ => η,fun _ => hη,fun _ => h⟩⟩

omit [IsProbabilityMeasure P] in
theorem cell_rep (hst : s ≤ t) (hη : Measurable[F s] η) (h : MemLp η 2 P) :
    let r := cellRep D hst hη h
    zeroExtendField (D.field s t η) = r.grid.productField r.data := by
  funext z
  have hx : zeroExtendField (D.field s t η) z = readAt (D.field s t η) z.2.1 (z.1,z.2.2) := by
    unfold zeroExtendField
    split
    · rfl
    next hn =>
      have hm : (z.1,z.2.2) ∉ (D.rectangle s t).carrier := fun hh => hn (s.2.trans hh.1.1.le)
      rw [read_cell,indicator_of_notMem hm]
  rw [hx,read_cell]
  change _ = ∑ _ : Fin 1, (Ioc (s:ℝ) (t:ℝ)).indicator
    (fun _ => ∑ _ : Fin 1, D.carrier.indicator (fun _ => η z.2.1) z.2.2) z.1
  by_cases hx : z.2.2 ∈ D.carrier <;> by_cases ht : z.1 ∈ Ioc (s:ℝ) (t:ℝ) <;>
    simp only [SpatialCell.rectangle,indicator,mem_prod,ht,hx] <;> simp

theorem cell_mem (hst : s ≤ t) (hη : Measurable[F s] η) (h : MemLp η 2 P) :
    MemLp (zeroExtendField (D.field s t η)) 2 (volume.prod (P.prod volume)) := by
  rw [cell_rep D hst hη h]
  exact (cellRep D hst hη h).grid.field_memLp _

theorem cell_value (hst : s ≤ t) (hη : Measurable[F s] η) (h : MemLp η 2 P) :
    ⇑(predictableIntegral W (D.predictable_field s t hη) (cell_mem D hst hη h)) =ᵐ[P]
      blockIntegral W D s t η := by
  let r := cellRep D hst hη h
  rw [predictableIntegral_grid W _ _ r (EventuallyEq.of_eq (cell_rep D hst hη h))]
  refine (r.grid.memLp_integral r.data W).coeFn_toLp.trans ?_
  refine ae_of_all _ fun ω => ?_
  change (∑ _ : Fin 1, ∑ _ : Fin 1, blockIntegral W D s t η ω) = _
  simp

theorem predictable_shift (hQ : Q ≪ P) (hv : V.value = value W K)
    (hst : s ≤ t) (hη : Measurable[F s] η) (hp : MemLp η 2 P) (hq : MemLp η 2 Q) :
    ⇑(predictableIntegral V (D.predictable_field s t hη) (cell_mem D hst hη hq)) =ᵐ[Q]
      fun ω => predictableIntegral W (D.predictable_field s t hη) (cell_mem D hst hη hp) ω -
        ∫ z, readAt (D.field s t η) ω z * readAt K ω z := by
  refine (cell_value V D hst hη hq).trans ?_
  filter_upwards [(cell_value W D hst hη hp).filter_mono hQ.ae_le] with ω h
  rw [block_shift W V D hv,h]

#print axioms predictable_shift
end Noise
end Theory05.Walsh
