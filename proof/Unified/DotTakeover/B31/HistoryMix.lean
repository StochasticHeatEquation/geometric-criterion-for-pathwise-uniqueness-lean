import Unified.DotTakeover.B31.HistorySolution
import Actual.WhiteSections
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! A fibre of the initial history can keep the full original driver.
Only the auxiliary state is sampled by conditional distribution. Neither
the history space nor the observation space has to be standard Borel. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace

open SHEClosed.Actual.Tight MeasurableSpace Unified.Stable
namespace Mark


variable {Ω B A E : Type*} [m : MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace A] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → B} {Y : Ω → A} {Z : Ω → State}

def observe (L : Ω → B) (Y : Ω → A) (ω : Ω) := (L ω,Y ω)

def attach (P : Measure Ω) [IsProbabilityMeasure P] (L : Ω → B)
    (Z : Ω → State) (hY : Measurable Y) (b : B) : Kernel Ω State :=
  (condDistrib Z (observe L Y) P).comap (fun ω => (b,Y ω)) (measurable_const.prodMk hY)

instance attach_markov (hY : Measurable Y) (b : B) :
    IsMarkovKernel (attach P L Z hY b) := by
  unfold attach
  infer_instance

theorem split_integral {U : Ω → B × A} (hU : Measurable U) (hZ : Measurable Z)
    {V : Set ((B × A) × State)} (hV : MeasurableSet V)
    {T : Set (B × A)} (hT : MeasurableSet T) :
    (∫⁻ u in T, condDistrib Z U P u (Prod.mk u ⁻¹' V) ∂P.map U) =
      P (U ⁻¹' T ∩ (fun ω => (U ω,Z ω)) ⁻¹' V) := by
  have hm := (hT.preimage (measurable_fst (β:=State))).inter hV
  have he := congrArg (fun ν : Measure ((B × A) × State) => ν (Prod.fst ⁻¹' T ∩ V))
    (compProd_map_condDistrib (μ:=P) hU.aemeasurable hZ.aemeasurable)
  change ((P.map U).compProd (condDistrib Z U P)) (Prod.fst ⁻¹' T ∩ V) =
    P.map (fun ω => (U ω,Z ω)) (Prod.fst ⁻¹' T ∩ V) at he
  rw [Measure.compProd_apply hm,Measure.map_apply (hU.prodMk hZ) hm] at he
  refine Eq.trans ?_ he
  rw [← lintegral_indicator hT]
  refine lintegral_congr_ae (Eventually.of_forall fun u => ?_)
  by_cases hu : u ∈ T
  · rw [indicator_of_mem hu]
    congr 1
    ext x
    simp [hu]
  · rw [indicator_of_notMem hu]
    have hx : Prod.mk u ⁻¹' (Prod.fst ⁻¹' T ∩ V) = ∅ := by ext x; simp [hu]
    change 0 = condDistrib Z U P u (Prod.mk u ⁻¹' (Prod.fst ⁻¹' T ∩ V))
    rw [hx,measure_empty]

theorem mix_event (hL : Measurable L) (hY : Measurable Y)
    (hi : IndepFun L Y P) (hZ : Measurable Z)
    {f : A × State → E} (hf : Measurable f) {S : Set E} (hS : MeasurableSet S) :
    ∀ᵐ b ∂P.map L,
      (P.compProd (attach P L Z hY b)).map (fun p => f (Y p.1,p.2)) S =
        condDistrib (fun ω => f (Y ω,Z ω)) L P b S := by
  let U := observe L Y
  let V := (fun p : (B × A) × State => f (p.1.2,p.2)) ⁻¹' S
  let k := fun u => condDistrib Z U P u (Prod.mk u ⁻¹' V)
  have hU : Measurable U := hL.prodMk hY
  have hV : MeasurableSet V := hS.preimage (hf.comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hk : Measurable k := Kernel.measurable_kernel_prodMk_left hV
  have hm : Measurable (fun p : Ω × State => f (Y p.1,p.2)) :=
    hf.comp ((hY.comp measurable_fst).prodMk measurable_snd)
  have he (b : B) :
      (P.compProd (attach P L Z hY b)).map (fun p => f (Y p.1,p.2)) S =
        ∫⁻ a, k (b,a) ∂P.map Y := by
    rw [Measure.map_apply hm hS,Measure.compProd_apply (hS.preimage hm)]
    change (∫⁻ w, k (b,Y w) ∂P) = ∫⁻ a, k (b,a) ∂P.map Y
    have hkb : Measurable (fun a : A => k (b,a)) :=
      hk.comp ((measurable_const (a:=b)).prodMk measurable_id)
    exact (lintegral_map hkb hY).symm
  simp_rw [he]
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hk.lintegral_prod_right'
    ((condDistrib (fun ω => f (Y ω,Z ω)) L P).measurable_coe hS)
  intro T hT _
  have hp := setLIntegral_prod (μ:=P.map L) (ν:=P.map Y) (s:=T) (t:=univ)
    k hk.aemeasurable
  rw [Measure.restrict_univ,← hi.map_prod_eq_prod_map_map hL.aemeasurable hY.aemeasurable] at hp
  rw [← hp]
  calc
    _ = P (U ⁻¹' (T ×ˢ univ) ∩ (fun w => (U w,Z w)) ⁻¹' V) :=
      split_integral hU hZ hV (hT.prod MeasurableSet.univ)
    _ = P (L ⁻¹' T ∩ (fun w => f (Y w,Z w)) ⁻¹' S) := by
      congr 1
      ext w
      simp [U,observe,V]
    _ = ∫⁻ w in L ⁻¹' T, condDistrib (fun ω => f (Y ω,Z ω)) L P (L w) S ∂P :=
      (setLIntegral_preimage_condDistrib hL (hf.comp (hY.prodMk hZ)).aemeasurable hS hT).symm
    _ = _ := (setLIntegral_map hT
      (Kernel.measurable_coe (condDistrib (fun ω => f (Y ω,Z ω)) L P) hS) hL).symm

theorem mix (hL : Measurable L) (hY : Measurable Y)
    (hi : IndepFun L Y P) (hZ : Measurable Z)
    {f : A × State → E} (hf : Measurable f) :
    ∀ᵐ b ∂P.map L,
      (P.compProd (attach P L Z hY b)).map (fun p => f (Y p.1,p.2)) =
        condDistrib (fun ω => f (Y ω,Z ω)) L P b := by
  obtain ⟨a,hp,hg,ha⟩ := count_pi E
  have hm : Measurable (fun p : Ω × State => f (Y p.1,p.2)) :=
    hf.comp ((hY.comp measurable_fst).prodMk measurable_snd)
  filter_upwards [ae_all_iff.mpr fun i => mix_event hL hY hi hZ hf (ha i)] with b hb
  refine ext_of_generate_finite (range a) hg.symm hp ?_ ?_
  · rintro _ ⟨i,rfl⟩
    exact hb i
  · rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ,measure_univ]

end Mark
end SHEUnified.Group11.Fibre
