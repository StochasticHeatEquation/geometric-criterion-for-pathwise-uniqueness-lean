import Unified.Theory05.NoiseControl

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}
namespace Shift
variable {Q : Measure Ω} {H K : Field Ω}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]


inductive Step (P Q : Measure Ω) (F : Filtration ℝ≥0 m) : Field Ω → Prop
  | cell (D : SpatialCell) {s u : ℝ≥0} {η : Ω → ℝ} (hs : s ≤ u)
      (he : Measurable[F s] η) (hp : MemLp η 2 P) (hq : MemLp η 2 Q) :
      Step P Q F (D.field s u η)
  | sum {n : ℕ} (J : Fin n → Field Ω) (hJ : ∀ i, Step P Q F (J i)) :
      Step P Q F (mix J (fun _ => 1))

omit m in
theorem clipped (D : SpatialCell) (s u t : ℝ≥0) (η : Ω → ℝ) :
    timeWindow 0 t (D.field s u η) = D.field s (max s (min u t)) η := by
  funext q ω x
  have h : q ∈ Ioc s (max s (min u t)) ↔ q ∈ Ioc 0 t ∧ q ∈ Ioc s u := by
    simp only [mem_Ioc,le_max_iff,le_min_iff]
    exact ⟨fun ⟨a,b⟩ => let c := b.resolve_left a.not_ge
                        ⟨⟨lt_of_le_of_lt bot_le a,c.2⟩,a,c.1⟩,
      fun ⟨a,b⟩ => ⟨b.1,Or.inr ⟨b.2,a.2⟩⟩⟩
  by_cases ha : q ∈ Ioc 0 t <;> by_cases hb : q ∈ Ioc s u <;>
    simp only [timeWindow,SpatialCell.field,h,ha,hb] <;> simp

omit m in
theorem pair_window (H K : Field Ω) (t : ℝ≥0) (ω : Ω) :
    cov H K t ω = ∫ z, readAt (timeWindow 0 t H) ω z * readAt K ω z := by
  rw [cov,slab_eq,← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  have he : z.1.toNNReal ∈ Ioc 0 t ↔ z.1 ∈ Ioc 0 (t:ℝ) := by
    simpa only [NNReal.coe_zero] using Noise.in_time (s := 0) (t := t) z.1
  by_cases h : z.1 ∈ Ioc 0 (t:ℝ) <;> simp only [indicator,mem_prod,mem_univ,and_true,
    readAt,timeWindow,he,h] <;> simp

variable (W : WhiteNoise P F) (V : WhiteNoise Q F)

def Valid (W : WhiteNoise P F) (V : WhiteNoise Q F) (K H : Field Ω) : Prop :=
  ∃ (p : PredictableField F H) (gp : Global P H) (gq : Global Q H),
    (∀ t ω, MemLp (readAt H ω) 2 (slab t)) ∧
    ∀ t, ⇑(integralUpTo V p gq t) =ᵐ[Q] fun ω => integralUpTo W p gp t ω - cov H K t ω

theorem valid_cell (hQ : Q ≪ P) (hv : V.value = Noise.value W K)
    (D : SpatialCell) {s u : ℝ≥0} {η : Ω → ℝ} (hs : s ≤ u)
    (he : Measurable[F s] η) (hp : MemLp η 2 P) (hq : MemLp η 2 Q) :
    Valid W V K (D.field s u η) := by
  refine ⟨D.predictable_field s u he,Noise.cell_mem D hs he hp,Noise.cell_mem D hs he hq,?_,?_⟩
  · intro t ω
    rw [show readAt (D.field s u η) ω =
        (D.rectangle s u).carrier.indicator (fun _ => η ω) from funext (Noise.read_cell D s u η ω)]
    exact (memLp_indicator_const 2 (D.rectangle s u).measurable.nullMeasurableSet
      (η ω) (Or.inr (D.rectangle s u).finiteVolume)).mono_measure
        (by rw [slab_eq]; exact Measure.restrict_le_self)
  intro t
  simp only [integralUpTo,pair_window,clipped]
  exact Noise.predictable_shift W V D hQ hv (le_max_left s (min u t)) he hp hq

theorem valid_sum (pk : PredictableField F K) (lk : LocallySquareIntegrable P K)
    (hQ : Q ≪ P) (J : Fin d → Field Ω) (hj : ∀ i, Valid W V K (J i)) :
    Valid W V K (mix J (fun _ => 1)) := by
  unfold Valid at hj
  choose p gp gq hread hr using hj
  let c := fun _ : Fin d => (1 : ℝ)
  refine ⟨pred_mix p c,global_mix gp c,global_mix gq c,?_,?_⟩
  · intro t ω
    exact memLp_finsetSum Finset.univ fun i _ => (hread i t ω).const_mul 1
  intro t
  rw [integral_mix V p gq c t,integral_mix W p gp c t]
  filter_upwards [lp_mix c (fun i => integralUpTo V (p i) (gq i) t),
    (lp_mix c (fun i => integralUpTo W (p i) (gp i) t)).filter_mono hQ.ae_le,
    ae_all_iff.mpr (fun i => hr i t),(lk t).filter_mono hQ.ae_le] with ω h1 h2 h3 h4
  have hx := (read_two pk t ω).mpr h4
  have hcov : cov (mix J c) K t ω = ∑ i, c i * cov (J i) K t ω := by
    simp only [cov,readAt,mix,Finset.sum_mul,mul_assoc]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    · exact fun i _ => ((hread i t ω).integrable_mul hx).const_mul _
  refine h1.trans ?_
  refine Eq.trans ?_ (congrArg₂ (· - ·) h2.symm hcov.symm)
  simp only [h3,mul_sub,Finset.sum_sub_distrib]

theorem valid_step (pk : PredictableField F K) (lk : LocallySquareIntegrable P K)
    (hQ : Q ≪ P) (hv : V.value = Noise.value W K) (h : Step P Q F H) :
    Valid W V K H := by
  induction h with
  | cell D hs he hp hq => exact valid_cell W V hQ hv D hs he hp hq
  | sum J _ ih => exact valid_sum W V pk lk hQ J ih

#print axioms valid_step
end Shift
end Theory05.Walsh
