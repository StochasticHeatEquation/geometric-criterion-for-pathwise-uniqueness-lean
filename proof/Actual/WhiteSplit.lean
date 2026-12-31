import Actual.WhiteTotal
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace
variable [IsProbabilityMeasure P] (W : WhiteNoise P F)
    {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {J : Filtration ℝ≥0 l} (V : WhiteNoise Q J)

def leftSet (A : NoiseSet) (t : ℝ≥0) : NoiseSet :=
  ⟨A.carrier ∩ {p | p.1 ≤ t}, A.measurable.inter (measurableSet_le measurable_fst measurable_const),
    fun _ hx => A.nonnegTime _ hx.1,ne_top_of_le_ne_top A.finiteVolume (measure_mono inter_subset_left)⟩

def rightSet (A : NoiseSet) (t : ℝ≥0) : NoiseSet :=
  ⟨A.carrier ∩ {p | (t:ℝ) < p.1}, A.measurable.inter (measurableSet_lt measurable_const measurable_fst),
    fun _ hx => A.nonnegTime _ hx.1,ne_top_of_le_ne_top A.finiteVolume (measure_mono inter_subset_left)⟩

theorem split_ind (A : NoiseSet) (t : ℝ≥0) :
    ind A = ind (leftSet A t) + ind (rightSet A t) := by
  have h (B : NoiseSet) : ⇑(ind B) =ᵐ[volume] B.carrier.indicator (fun _ => (1:ℝ)) :=
    indicatorConstLp_coeFn
  apply Lp.ext
  filter_upwards [h A,h (leftSet A t),h (rightSet A t),Lp.coeFn_add (ind (leftSet A t))
    (ind (rightSet A t))] with x hx hl hr he
  rw [hx,he,Pi.add_apply,hl,hr]
  by_cases hx' : x ∈ A.carrier <;> rcases le_or_gt x.1 (t:ℝ) with k|k <;>
    simp [leftSet,rightSet,indicator,hx',k,not_lt,not_le]

theorem split_white (A : NoiseSet) (t : ℝ≥0) :
    W.value A =ᵐ[P] W.value (leftSet A t) + W.value (rightSet A t) := by
  let B := ![A,leftSet A t,rightSet A t]
  let c := ![(1:ℝ),-1,-1]
  obtain ⟨v,hv,hl⟩ := W.gaussian 3 B c
  rw [← ind_cov] at hv
  have hz : v = 0 := by
    apply NNReal.eq
    rw [hv]
    simp [B,c,Fin.sum_univ_three,split_ind A t,add_left_comm,add_comm]
  rw [hz,gaussianReal_zero_var] at hl
  have hm : Measurable (fun ω => ∑ i, c i * W.value (B i) ω) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (W.measurable _)
  have he : ∀ᵐ ω ∂P, (∑ i, c i * W.value (B i) ω) = 0 := by
    rw [← ae_map_iff hm.aemeasurable (measurableSet_singleton (0:ℝ)),hl]
    simp
  filter_upwards [he] with ω h
  simp only [B,c,Fin.sum_univ_three] at h
  simp at h
  rw [Pi.add_apply]
  linarith

@[instance_reducible] def allNoise (W : WhiteNoise P F) :=
  MeasurableSpace.comap (totalWhite W) inferInstance

theorem past_le_all (t : ℝ≥0) : W.rawFiltration t ≤ allNoise W := by
  have h : Measurable[allNoise W] (totalWhite W) := Measurable.of_comap_le le_rfl
  exact iSup_le fun A => ((measurable_pi_apply A.val).comp h).comap_le

theorem white_split_le (t : ℝ≥0) :
    allNoise W ≤ aug P (W.rawFiltration t ⊔ futureNoise W.value t) := by
  apply Measurable.comap_le
  apply @Measurable.of_eval Ω NoiseSet (fun _ => ℝ) (aug P (W.rawFiltration t ⊔ futureNoise W.value t)) _
  intro A
  have hl : Measurable[W.rawFiltration t] (W.value (leftSet A t)) :=
    Measurable.of_comap_le (le_iSup_of_le ⟨leftSet A t,fun _ hx => hx.2⟩ le_rfl)
  have hr : Measurable[futureNoise W.value t] (W.value (rightSet A t)) :=
    Measurable.of_comap_le (le_iSup_of_le ⟨rightSet A t,fun _ hx => hx.2⟩ le_rfl)
  exact aug_meas ((hl.mono le_sup_left le_rfl).add (hr.mono le_sup_right le_rfl)) (split_white W A t)

end SHEClosed.Actual.Tight
