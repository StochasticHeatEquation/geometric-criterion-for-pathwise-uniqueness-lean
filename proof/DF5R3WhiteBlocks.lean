import DF5R3WhitePull

/-! The two stochastic integrals agree on each predictable block, hence
on the full predictable L² subspace. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local20.Window.White
set_option maxHeartbeats 1800000

open Shift.Transport
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {h : ℝ≥0} (hh : 0 < h) (x : ℝ)

variable {s t : ℝ≥0} {A : Set Ω} (W : WhiteNoise P F)

theorem block_test (hst : s ≤ t) (hA : MeasurableSet[F s] A) (D : SpatialCell) :
    ((blockRep hst hA D).value W : Ω → ℝ) =ᵐ[P] A.indicator (W.value (D.rectangle s t)) := by
  let r := blockRep (P:=P) hst hA D
  refine (r.grid.memLp_integral r.data W).coeFn_toLp.trans (Eventually.of_forall fun ω => ?_)
  by_cases hw : ω ∈ A <;>
    simp [r,blockRep,ElementaryGrid.integral,ElementarySlab.integral,blockIntegral,hw]
  change ∑ _ : Fin 1, ((Finset.univ : Finset (Fin 1)).card : ℝ) * W.value (D.rectangle s t) ω =
      W.value (D.rectangle s t) ω
  simp

theorem agree_blocks : ∀ B ∈ predictableBlocks (speed F hh),
    HasIndicator (agree hh x W (normalized hh x W)) B := by
  rintro _ ⟨s,t,hst,A,hA,D,rfl⟩
  let r := blockRep (P:=P) hst hA D
  have hst' : h*s ≤ h*t := mul_le_mul_of_nonneg_left hst hh.le
  have hA' : MeasurableSet[F (h*s)] A := hA
  let q := blockRep (P:=P) hst' hA' (spatial hh x D)
  obtain ⟨hm,hf,_⟩ := hasIndicator_block (P:=P)
    (show predictableBlock s t A D ∈ predictableBlocks (speed F hh) from ⟨s,t,hst,A,hA,D,rfl⟩)
  refine ⟨hm,hf,?_⟩
  have hrep : indicatorConstLp 2 hm hf (1:ℝ) = r.field := by
    apply Lp.ext
    refine indicatorConstLp_coeFn.trans (EventuallyEq.trans ?_ (r.grid.field_memLp r.data).coeFn_toLp.symm)
    exact Eventually.of_forall fun z => congrFun (blockRep_field hst hA D).symm z
  rw [hrep]
  have hp : pull hh x P r.field = (q.scale (gain h)).field := by
    rw [GridRep.field_scale]
    apply Lp.ext
    filter_upwards [pull_ae hh x r.field,reverse_ae hh x (r.grid.field_memLp r.data).coeFn_toLp,
      Lp.coeFn_smul (gain h) q.field,(q.grid.field_memLp q.data).coeFn_toLp] with z ha hb hc hd
    refine ha.trans (Eq.trans ?_ hc.symm)
    change gain h * r.field (reverseMap h x z) = gain h * q.field z
    apply congrArg (gain h * ·)
    refine hb.trans (Eq.trans ?_ hd.symm)
    rw [show r.grid.productField r.data = _ from blockRep_field (P:=P) hst hA D,
      show q.grid.productField q.data = _ from blockRep_field (P:=P) hst' hA' (spatial hh x D)]
    have e : reverseMap h x z ∈ predictableBlock s t A D ↔
        z ∈ predictableBlock (h*s) (h*t) A (spatial hh x D) :=
      and_congr (time_back hh s t z.1) Iff.rfl
    by_cases hv : reverseMap h x z ∈ predictableBlock s t A D
    · rw [indicator_of_mem hv,indicator_of_mem (e.mp hv)]
    · rw [indicator_of_notMem hv,indicator_of_notMem (mt e.mpr hv)]
  have hv : r.value (normalized hh x W) = (q.scale (gain h)).value W := by
    rw [GridRep.value_scale]
    apply Lp.ext
    refine (block_test (normalized hh x W) hst hA D).trans ?_
    filter_upwards [Lp.coeFn_smul (gain h) (q.value W),block_test W hst' hA' (spatial hh x D)]
      with z hz hz'
    rw [hz,Pi.smul_apply,smul_eq_mul]
    change _ = gain h * (blockRep hst' hA' (spatial hh x D)).value W z
    rw [hz']
    by_cases ha : z ∈ A
    · rw [indicator_of_mem ha,indicator_of_mem ha]
      change gain h * W.value (window hh x (D.rectangle s t)) z = _
      rw [window_rect]
    · rw [indicator_of_notMem ha,indicator_of_notMem ha,mul_zero]
  have hq := (elementarySubspace P F).le_topologicalClosure (q.scale (gain h)).element.property
  refine ⟨(elementarySubspace P _).le_topologicalClosure r.element.property,
    show pull hh x P r.field ∈ dom P F by rw [hp]; exact hq,?_⟩
  exact (closureIntegral_grid (normalized hh x W) r).trans
    (hv.trans ((closureIntegral_grid W (q.scale (gain h))).symm.trans
      (congrArg (closureIntegral W) (Subtype.ext hp.symm))))

theorem transfer {H K J : ℝ≥0 → Ω → ℝ → ℝ}
    (p : PredictableField F H) (q : PredictableField F K) (r : PredictableField (speed F hh) J)
    (f : MemLp (zeroExtendField H) 2 (μ P)) (g : MemLp (zeroExtendField K) 2 (μ P))
    (j : MemLp (zeroExtendField J) 2 (μ P))
    (he : ∀ z : Cube Ω, gain h * zeroExtendField J (reverseMap h x z) =
        zeroExtendField H z - zeroExtendField K z) :
    predictableIntegral (normalized hh x W) r j =
      predictableIntegral W p f - predictableIntegral W q g := by
  obtain ⟨_,_,hte⟩ := of_blocks (agree_closed hh x W (normalized hh x W))
    (agree_blocks hh x W) r j
  have hp : pull hh x P (j.toLp _) = f.toLp _ - g.toLp _ := by
    apply Lp.ext
    refine (pull_ae hh x (j.toLp _)).trans ?_
    filter_upwards [reverse_ae hh x j.coeFn_toLp,Lp.coeFn_sub (f.toLp _) (g.toLp _),
      f.coeFn_toLp,g.coeFn_toLp] with z ha hb hc hd
    rw [ha,hb,Pi.sub_apply,hc,hd]
    exact he z
  unfold predictableIntegral
  rw [← map_sub]
  exact hte.trans (congrArg (closureIntegral W) (Subtype.ext hp))

end Unified.Local20.Window.White

#check @Unified.Local20.Window.White.block_test
#print axioms Unified.Local20.Window.White.block_test
#check @Unified.Local20.Window.White.agree_blocks
#print axioms Unified.Local20.Window.White.agree_blocks
#check @Unified.Local20.Window.White.transfer
#print axioms Unified.Local20.Window.White.transfer
