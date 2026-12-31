import CellGaussian
import SheTheorem.GlobalNoisePath

/-! The Brownian versions are built from the given white noise. No
independence of a second copy, or choice of a new driving law, occurs. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open Unified.Theory11 SHEUnified.R4 SHEClosed.Actual.Tight
namespace DotCM.Cells
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {S : Finset ℤ} (W : WhiteNoise P F) (M : Model S) (i : S)

def spatial : SpatialCell where
  carrier := zone M i
  measurable := measurableSet_Ico
  finiteVolume := by rw [zone,Real.volume_Ico]; exact ENNReal.ofReal_ne_top

def brownian (t : ℝ≥0) (ω : Ω) := globalNoise W (spatial M i) ω t / Real.sqrt M.l

theorem brownian_ae (t : ℝ≥0) :
    ∀ᵐ ω ∂P, W.value (cell M i 0 t) ω / Real.sqrt M.l = brownian W M i t ω := by
  filter_upwards [globalNoise_ae W (spatial M i) t] with ω h
  exact congrArg (· / Real.sqrt M.l) h.symm

theorem brownian_fresh (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (F s) (MeasurableSpace.comap (brownian W M i t - brownian W M i s) inferInstance) P := by
  let A := cell M i s t
  have hp : Measurable[futureNoise W.value s] (W.value A) := by
    exact Measurable.of_comap_le (le_iSup (fun B : {B : NoiseSet // ∀ z ∈ B.carrier,
      (s:ℝ) < z.1} => MeasurableSpace.comap (W.value B.val) inferInstance)
        ⟨A,fun _ h => h.1.1⟩)
  let V := fun ω => W.value A ω / Real.sqrt M.l
  have hv : Measurable[futureNoise W.value s] V := hp.div_const _
  have he : (brownian W M i t - brownian W M i s) =ᵐ[P] V := by
    filter_upwards [brownian_ae W M i t,brownian_ae W M i s,
      W.rectangle_split_ae (spatial M i) (s:=0) bot_le hst] with ω ht hs h
    change W.value (cell M i 0 t) ω = W.value (cell M i 0 s) ω + W.value A ω at h
    rw [Pi.sub_apply,← ht,← hs,h,add_div,add_sub_cancel_left]
  rw [Indep_iff]
  rintro B _ hB ⟨D,hD,rfl⟩
  have e : (brownian W M i t - brownian W M i s) ⁻¹' D =ᵐ[P] V ⁻¹' D := by
    filter_upwards [he] with ω h
    simp only [mem_preimage,h]
  rw [measure_congr (show B ∩ _ =ᵐ[P] B ∩ (V ⁻¹' D) from
    (show B =ᵐ[P] B from by rfl).inter e),measure_congr e]
  exact (Indep_iff ..).mp (W.future s) B _ hB (hv hD)

theorem independent_from_past {Z : ℝ≥0 → Ω → ℝ} (ha : Adapted F Z)
    (hf : ∀ s t, s ≤ t → Indep (F s) (MeasurableSpace.comap (Z t - Z s) inferInstance) P) :
    HasIndepIncrements Z P := by
  intro n t ht
  let X := fun j : Fin n => Z (t j.succ) - Z (t j.castSucc)
  change iIndepFun X P
  rw [iIndepFun_iff]
  intro s D hD
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert j s h ih =>
    have hj : j ∉ s := fun h' => (h j h').false
    have hs := fun k (hk : k ∈ s) => hD k (Finset.mem_insert_of_mem hk)
    have hm : MeasurableSet[F (t j.castSucc)] (⋂ k ∈ s, D k) := by
      apply MeasurableSet.biInter (s.finite_toSet.countable)
      intro k hk
      have he := ht (Fin.succ_le_castSucc_iff.mpr (h k hk))
      have hX : Measurable[F (t j.castSucc)] (X k) :=
        ((ha _).mono (F.mono he) le_rfl).sub
          ((ha _).mono (F.mono ((ht (Fin.castSucc_le_succ k)).trans he)) le_rfl)
      exact hX.comap_le _ (hs k hk)
    rw [Finset.set_biInter_insert,Finset.prod_insert hj,← ih hs]
    exact (Indep_iff ..).mp (hf _ _ (ht (Fin.castSucc_le_succ j))).symm
      _ _ (hD j (Finset.mem_insert_self ..)) hm

variable [F.IsComplete P]

theorem brownian_adapted : Adapted F (brownian W M i) :=
  fun t => (globalNoise_measurable W (spatial M i) t).div_const _

theorem brownian_law (t : ℝ≥0) : HasLaw (brownian W M i t) (gaussianReal 0 t) P := by
  refine ⟨((brownian_adapted W M i t).mono (F.le t) le_rfl).aemeasurable,?_⟩
  obtain ⟨v,hv,hl⟩ := W.marginal (cell M i 0 t)
  have hvol : (v:ℝ) = (t:ℝ)*M.l := by
    rw [hv,measureReal_def,cell,Measure.volume_eq_prod,Measure.prod_prod,zone,
      Real.volume_Ico,Real.volume_Ioc,NNReal.coe_zero,sub_zero,
      show ((i.val:ℝ)+1)*M.l - (i.val:ℝ)*M.l = M.l by ring,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal t.coe_nonneg,ENNReal.toReal_ofReal M.hl.le]
  let f := fun x : ℝ => x / Real.sqrt M.l
  have hm : Measurable f := measurable_id.div_const _
  rw [← Measure.map_congr (brownian_ae W M i t)]
  change P.map (f ∘ W.value (cell M i 0 t)) = _
  rw [← Measure.map_map hm (W.measurable _),hl]
  unfold f
  rw [gaussianReal_map_div_const,zero_div]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_div,hvol]
  change (t:ℝ)*M.l / (Real.sqrt M.l)^2 = (t:ℝ)
  rw [Real.sq_sqrt M.hl.le,mul_div_cancel_right₀ _ M.hl.ne']

theorem actual_brownian : CellBrownian P F (brownian W M i) := by
  have ha := brownian_adapted W M i
  have hf := brownian_fresh W M i
  refine ⟨⟨(independent_from_past ha hf).isPreBrownianReal_of_hasLaw
    (brownian_law W M i),?_⟩,ha,hf⟩
  exact ae_of_all _ fun ω => (globalNoise_continuous W (spatial M i) ω).div_const _

end DotCM.Cells
#print axioms DotCM.Cells.brownian_ae
#print axioms DotCM.Cells.brownian_fresh
#print axioms DotCM.Cells.actual_brownian
