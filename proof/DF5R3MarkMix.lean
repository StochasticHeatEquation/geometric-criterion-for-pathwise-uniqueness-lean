import DF5R3JointCuts
import Unified.DotTakeover.B31.HistoryFull

open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre.DF5
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace SHEClosed.Actual.Tight MeasurableSpace
set_option maxHeartbeats 1400000

open Unified.Stable
namespace Lifting
open SHEUnified.Group11.Fibre.Mark

/-! Lift the full marked driver by a conditional kernel for the *pair* of fields.
The input contains all positive-time counts. -/
section
variable {Ω B A E : Type*} [m : MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace A] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → B} {Y : Ω → A} {Z : Ω → Duo}

def attach₂ (P : Measure Ω) [IsProbabilityMeasure P] (L : Ω → B)
    (Z : Ω → Duo) (hY : Measurable Y) (b : B) : Kernel Ω Duo :=
  (condDistrib Z (Mark.observe L Y) P).comap (fun ω => (b,Y ω)) (measurable_const.prodMk hY)

instance attach_markov (hY : Measurable Y) (b : B) :
    IsMarkovKernel (attach₂ P L Z hY b) := by
  unfold attach₂
  infer_instance

theorem split_integral₂ {U : Ω → B × A} (hU : Measurable U) (hZ : Measurable Z)
    {V : Set ((B × A) × Duo)} (hV : MeasurableSet V)
    {T : Set (B × A)} (hT : MeasurableSet T) :
    (∫⁻ u in T, condDistrib Z U P u (Prod.mk u ⁻¹' V) ∂P.map U) =
      P (U ⁻¹' T ∩ (fun ω => (U ω,Z ω)) ⁻¹' V) := by
  have hm := (hT.preimage (measurable_fst (β:=Duo))).inter hV
  have he := congrArg (fun ν : Measure ((B × A) × Duo) => ν (Prod.fst ⁻¹' T ∩ V))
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

theorem mix_event₂ (hL : Measurable L) (hY : Measurable Y)
    (hi : IndepFun L Y P) (hZ : Measurable Z)
    {f : A × Duo → E} (hf : Measurable f) {S : Set E} (hS : MeasurableSet S) :
    ∀ᵐ b ∂P.map L,
      (P.compProd (attach₂ P L Z hY b)).map (fun p => f (Y p.1,p.2)) S =
        condDistrib (fun ω => f (Y ω,Z ω)) L P b S := by
  let U := Mark.observe L Y
  let V := (fun p : (B × A) × Duo => f (p.1.2,p.2)) ⁻¹' S
  let k := fun u => condDistrib Z U P u (Prod.mk u ⁻¹' V)
  have hU : Measurable U := hL.prodMk hY
  have hV : MeasurableSet V := hS.preimage (hf.comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hk : Measurable k := Kernel.measurable_kernel_prodMk_left hV
  have hm : Measurable (fun p : Ω × Duo => f (Y p.1,p.2)) :=
    hf.comp ((hY.comp measurable_fst).prodMk measurable_snd)
  have he (b : B) :
      (P.compProd (attach₂ P L Z hY b)).map (fun p => f (Y p.1,p.2)) S =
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
      split_integral₂ hU hZ hV (hT.prod MeasurableSet.univ)
    _ = P (L ⁻¹' T ∩ (fun w => f (Y w,Z w)) ⁻¹' S) := by
      congr 1
      ext w
      simp [U,Mark.observe,V]
    _ = ∫⁻ w in L ⁻¹' T, condDistrib (fun ω => f (Y ω,Z ω)) L P (L w) S ∂P :=
      (setLIntegral_preimage_condDistrib hL (hf.comp (hY.prodMk hZ)).aemeasurable hS hT).symm
    _ = _ := (setLIntegral_map hT
      (Kernel.measurable_coe (condDistrib (fun ω => f (Y ω,Z ω)) L P) hS) hL).symm

theorem mix₂ (hL : Measurable L) (hY : Measurable Y)
    (hi : IndepFun L Y P) (hZ : Measurable Z)
    {f : A × Duo → E} (hf : Measurable f) :
    ∀ᵐ b ∂P.map L,
      (P.compProd (attach₂ P L Z hY b)).map (fun p => f (Y p.1,p.2)) =
        condDistrib (fun ω => f (Y ω,Z ω)) L P b := by
  obtain ⟨a,hp,hg,ha⟩ := count_pi E
  have hm : Measurable (fun p : Ω × Duo => f (Y p.1,p.2)) :=
    hf.comp ((hY.comp measurable_fst).prodMk measurable_snd)
  filter_upwards [ae_all_iff.mpr fun i => mix_event₂ hL hY hi hZ hf (ha i)] with b hb
  refine ext_of_generate_finite (range a) hg.symm hp ?_ ?_
  · rintro _ ⟨i,rfl⟩
    exact hb i
  · rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ,measure_univ]


end

section
variable {Ω B : Type*} [m : MeasurableSpace Ω] [mB : MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {α : Index} (D : MarkedPRM α P F)

variable [F.IsComplete P] {L : Ω → B}

abbrev draw₂ (L : Ω → B) (Z : Ω → Duo) (b : B) :=
  attach₂ P L Z (observe_counts D) b

theorem causal_one₂ {Z : Ω → Duo} (hL : Measurable[F 0] L) (hZ : Measurable Z)
    (t : ℝ≥0) {S : Set Duo} (hS : MeasurableSet S)
    (hZS : MeasurableSet[F t] (Z ⁻¹' S)) :
    ∀ᵐ b ∂P.map L, Measurable[F t] (fun ω => draw₂ D L Z b ω S) := by
  let I := Mark.counts D ⊓ F t
  letI : MeasurableSpace Ω := m
  let U := Mark.observe L (see (Mark.counts D))
  let V := Mark.observe L (see I)
  let G := MeasurableSpace.comap V inferInstance
  let R := MeasurableSpace.comap U inferInstance
  letI : MeasurableSpace Ω := m
  have hU : Measurable U := (hL.mono (F.le _) le_rfl).prodMk (observe_counts D)
  have hg : G ≤ F t := by
    rw [show G = mB.comap L ⊔ I from view_input L I]
    exact sup_le (hL.comap_le.trans (F.mono bot_le)) inf_le_right
  have hgr : G ≤ R := by
    rw [show G = mB.comap L ⊔ I from view_input L I,
      show R = mB.comap L ⊔ Mark.counts D from view_input L _]
    exact sup_le_sup le_rfl inf_le_left
  have hsplit : R ≤ aug P (G ⊔ futureCounts D.count t) := by
    rw [show G = mB.comap L ⊔ I from view_input L I,
      show R = mB.comap L ⊔ Mark.counts D from view_input L _]
    refine sup_le ((le_sup_left.trans le_sup_left).trans (le_aug P _)) ?_
    exact (counts_split D t).trans (aug_mono (sup_le_sup le_sup_right le_rfl))
  let g := (Z ⁻¹' S).indicator (fun _ => (1:ℝ))
  let k := fun u => (condDistrib Z U P u).real S
  have hk : Measurable k := ((condDistrib Z U P).measurable_coe hS).ennreal_toReal
  have he : (fun z => k (U z)) =ᵐ[P] P[g | G] :=
    (condDistrib_ae_eq_condExp (μ:=P) hU hZ hS).trans
      (project_future (F.le t) (future_le D t) (D.future t) hg hgr hU.comap_le hsplit
        (measurable_const.indicator hZS) ((integrable_const _).indicator (hZ hS))).symm
  have hm : Measurable[G] P[g | G] := stronglyMeasurable_condExp.measurable
  obtain ⟨f,hf,hf'⟩ := hm.exists_eq_measurable_comp
  let forget : View (Mark.counts D) → View I := fun x => x
  have hforget : Measurable forget := fun s hs => (show I ≤ Mark.counts D from inf_le_left) s hs
  let read := fun u : B × View (Mark.counts D) => f (u.1,forget u.2)
  have hread : Measurable read := hf.comp
    (measurable_fst.prodMk (hforget.comp measurable_snd))
  have ha : ∀ᵐ u ∂P.map U, k u = read u := by
    rw [ae_map_iff hU.aemeasurable (measurableSet_eq_fun hk hread)]
    exact he.trans (EventuallyEq.of_eq hf')
  have hu : P.map U = (P.map L).prod (P.map (see (Mark.counts D))) :=
    (counts_indep D hL).map_prod_eq_prod_map_map
      (hL.mono (F.le _) le_rfl).aemeasurable (observe_counts D).aemeasurable
  rw [hu] at ha
  filter_upwards [Measure.ae_ae_of_ae_prod ha] with b hb
  have hbk : (fun ω => (draw₂ D L Z b ω).real S) =ᵐ[P] (fun ω => f (b,see I ω)) :=
    ae_of_ae_map (observe_counts D).aemeasurable hb
  have hbf : Measurable[F t] (fun ω => f (b,see I ω)) :=
    hf.comp (measurable_const.prodMk (see_meas inf_le_right))
  have h := (aug_meas hbf hbk).mono (aug_filter F t) le_rfl
  convert h.ennreal_ofReal using 1
  funext ω
  exact (ENNReal.ofReal_toReal (measure_ne_top (draw₂ D L Z b ω) S)).symm

end

end Lifting

end SHEUnified.Group11.Fibre.DF5

#check @SHEUnified.Group11.Fibre.DF5.Lifting.mix₂
#print axioms SHEUnified.Group11.Fibre.DF5.Lifting.mix₂
#check @SHEUnified.Group11.Fibre.DF5.Lifting.causal_one₂
#print axioms SHEUnified.Group11.Fibre.DF5.Lifting.causal_one₂
