import Unified.RenewWalshDensity
import Unified.RenewWalshTerminal
import Unified.RenewBlock

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    {H : ℝ≥0 → Ω → ℝ → ℝ}

namespace Transport
variable [F.IsComplete P] [F.IsRightContinuous] {s t : ℝ≥0} {A : Set Ω}
    {W : WhiteNoise P F} {V : WhiteNoise P (filtration hτ)}

omit m in
theorem block_back (τ : Ω → ℝ≥0) (s t : ℝ≥0) (A : Set Ω) (D : SpatialCell) :
    (predictableBlock s t A D).indicator (fun _ => (1:ℝ)) ∘ back τ =
      zeroExtendField (delayedBlock τ s t A D) := by
  funext p
  have he : p.1 - τ p.2.1 ∈ Ioc (s:ℝ) t ↔
      0 ≤ p.1 ∧ τ p.2.1+s < p.1.toNNReal ∧ p.1.toNNReal ≤ τ p.2.1+t := by
    rw [mem_Ioc,lt_sub_iff_add_lt,sub_le_iff_le_add,Real.lt_toNNReal_iff_coe_lt,
      Real.toNNReal_le_iff_le_coe,NNReal.coe_add,NNReal.coe_add,add_comm (s:ℝ),add_comm (t:ℝ)]
    exact ⟨fun h => ⟨(add_nonneg (τ _).coe_nonneg s.coe_nonneg).trans h.1.le,h⟩,And.right⟩
  simp only [Function.comp_apply,predictableBlock,back,indicator,mem_prod,he,
    zeroExtendField,delayedBlock,cell]
  split_ifs <;> grind

theorem block_value (hst : s ≤ t) (hA : MeasurableSet[filtration hτ s] A) (D : SpatialCell)
    (hr : RectShift hτ W V) (hf : MemLp (zeroExtendField (delayedBlock τ s t A D)) 2 (μ P)) :
    (blockRep hst hA D).value V = predictableIntegral W (delayed_pred hτ hst hA D) hf := by
  let r := blockRep (P := P) hst hA D
  have he := terminal_local W (delayed_pred hτ hst hA D) hf (delayed_local P τ s t A D)
    (X := A.indicator (V.value (D.rectangle s t)))
  apply Lp.ext
  refine EventuallyEq.trans ?_ (he ?_).symm
  · refine (r.grid.memLp_integral r.data V).coeFn_toLp.trans (Eventually.of_forall fun ω => ?_)
    by_cases hw : ω ∈ A <;>
      simp [r,blockRep,ElementaryGrid.integral,ElementarySlab.integral,blockIntegral,hw]
    change ∑ _ : Fin 1, ((Finset.univ : Finset (Fin 1)).card : ℝ) * V.value (D.rectangle s t) ω =
      V.value (D.rectangle s t) ω
    simp
  · filter_upwards [delayed_eq W hτ hst hA D,hr D s t hst] with ω hw hv
    obtain ⟨N,hN⟩ := exists_nat_ge (τ ω+t)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [hw n (hN.trans (Nat.cast_le.mpr hn))]
    by_cases ha : ω ∈ A <;> simp [ha,hv]

theorem agree_blocks (hr : RectShift hτ W V) :
    ∀ B ∈ predictableBlocks (filtration hτ), HasIndicator (agree hτ W V) B := by
  rintro _ ⟨s,t,hst,A,hA,D,rfl⟩
  let r := blockRep (P := P) hst hA D
  obtain ⟨hm,hf,_⟩ := hasIndicator_block (P:=P)
    (show predictableBlock s t A D ∈ predictableBlocks (filtration hτ) from ⟨s,t,hst,A,hA,D,rfl⟩)
  refine ⟨hm,hf,?_⟩
  have hrep : indicatorConstLp 2 hm hf (1:ℝ) = r.field := by
    apply Lp.ext
    refine indicatorConstLp_coeFn.trans (EventuallyEq.trans ?_ (r.grid.field_memLp r.data).coeFn_toLp.symm)
    exact Eventually.of_forall fun x => congrFun (blockRep_field hst hA D).symm x
  rw [hrep]
  have he : r.grid.productField r.data ∘ back τ = zeroExtendField (delayedBlock τ s t A D) :=
    (congrArg (· ∘ back τ) (blockRep_field (P:=P) hst hA D)).trans (block_back ..)
  have hi : MemLp (zeroExtendField (delayedBlock τ s t A D)) 2 (μ P) := by
    rw [← he]
    exact (r.grid.field_memLp r.data).comp_measurePreserving (back_pres hτ P)
  have hp : pull hτ P r.field = hi.toLp _ :=
    MemLp.toLp_congr ((r.grid.field_memLp r.data).comp_measurePreserving (back_pres hτ P)) hi
      (Eventually.of_forall (congrFun he))
  have hh := (delayed_pred hτ hst hA D).mem_closure hi
  refine ⟨(elementarySubspace P _).le_topologicalClosure r.element.property,hp.symm ▸ hh,?_⟩
  exact (closureIntegral_grid V r).trans ((block_value hτ hst hA D hr hi).trans
    (congrArg (closureIntegral W) (Subtype.ext hp.symm)))

theorem transfer (hr : RectShift hτ W V) {K : ℝ≥0 → Ω → ℝ → ℝ}
    (h : PredictableField (filtration hτ) H) (hf : MemLp (zeroExtendField H) 2 (μ P))
    (k : PredictableField F K) (kf : MemLp (zeroExtendField K) 2 (μ P))
    (he : zeroExtendField H ∘ back τ = zeroExtendField K) :
    predictableIntegral V h hf = predictableIntegral W k kf := by
  obtain ⟨_,_,heq⟩ := of_blocks (agree_closed hτ W V) (agree_blocks hτ hr) h hf
  have hp : pull hτ P (hf.toLp _) = kf.toLp _ :=
    MemLp.toLp_congr (hf.comp_measurePreserving (back_pres hτ P)) kf (Eventually.of_forall (congrFun he))
  exact heq.trans (congrArg (closureIntegral W) (Subtype.ext hp))

end Transport
end Unified.Shift
