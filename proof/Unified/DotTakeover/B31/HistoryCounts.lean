import Unified.DotTakeover.B31.HistoryMix
import Actual.Joined
import Unified.CouplePRM

/-! An observation of all positive-time marked counts. The past includes
the cut. No assumption on independent increments of an enlarged driver
is made here. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace

open SHEClosed.Actual.Tight MeasurableSpace Unified.Stable
namespace Mark


variable {Ω B : Type*} [m : MeasurableSpace Ω] [mB : MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {α : Index} (D : MarkedPRM α P F)

def View {Ω : Type*} (_A : MeasurableSpace Ω) := Ω
instance viewSpace (A : MeasurableSpace Ω) : MeasurableSpace (View A) := A
def see (A : MeasurableSpace Ω) (ω : Ω) : View A := ω

omit m in
theorem view_comap (A : MeasurableSpace Ω) :
    (inferInstance : MeasurableSpace (View A)).comap (see A) = A := by
  change A.comap id = A
  exact comap_id

omit m in
theorem see_meas {A R : MeasurableSpace Ω} (h : A ≤ R) : Measurable[R] (see A) :=
  fun _ hs => h _ hs

theorem view_input (L : Ω → B) (A : MeasurableSpace Ω) :
    (inferInstance : MeasurableSpace (B × View A)).comap (observe L (see A)) =
      mB.comap L ⊔ A := by
  exact (MeasurableSpace.comap_prodMk L (see A)).trans
    (congrArg (fun H => mB.comap L ⊔ H) (view_comap A))

theorem aug_twice {A : MeasurableSpace Ω} : aug P (aug P A) ≤ aug P A := by
  rintro s ⟨u,⟨v,hv,he⟩,hs⟩
  exact ⟨v,hv,hs.trans he⟩

@[instance_reducible] def counts := aug P (futureCounts D.count 0)

theorem count_known {t : ℝ≥0} (A : Window α) (hA : ∀ p ∈ A.carrier, t < p.1) :
    Measurable[futureCounts D.count t] (D.count A) :=
  Measurable.of_comap_le (le_iSup (fun U : {U : Window α // ∀ p ∈ U.carrier, t < p.1} =>
    MeasurableSpace.comap (D.count U.val) inferInstance) ⟨A,hA⟩)

theorem counts_split (t : ℝ≥0) :
    counts D ≤ aug P ((counts D ⊓ F t) ⊔ futureCounts D.count t) := by
  let R := (counts D ⊓ F t) ⊔ futureCounts D.count t
  letI : MeasurableSpace Ω := m
  suffices h : futureCounts D.count 0 ≤ aug P R from (aug_mono h).trans aug_twice
  apply iSup_le
  rintro ⟨A,hA⟩
  let B := A.take {p | p.1 ≤ t} (measurableSet_le measurable_fst measurable_const)
  let C := A.take {p | t < p.1} (measurableSet_lt measurable_const measurable_fst)
  have hd : Disjoint B.carrier C.carrier :=
    disjoint_left.mpr fun p hb hc => (not_lt.mpr (show p.1 ≤ t from hb.2)) hc.2
  have hu : A.carrier = B.carrier ∪ C.carrier := by
    ext p
    simp only [B,C,Window.take,mem_union,mem_inter_iff,mem_ofPred_eq]
    grind
  have he : D.count A =ᵐ[P] D.count B + D.count C := by
    filter_upwards [D.version A,D.version B,D.version C] with ω ha hb hc
    rw [hu,measure_union hd C.measurable,hb,hc,← Nat.cast_add] at ha
    exact Nat.cast_injective (R:=ℝ≥0∞) ha.symm
  have hb : Measurable[counts D] (D.count B) :=
    (count_known D B (t:=0) (fun p hp => hA p hp.1)).mono (le_aug P _) le_rfl
  have hb' : Measurable[R] (D.count B) := Measurable.of_comap_le
    (le_sup_of_le_left (le_inf hb.comap_le (D.past t B fun _ hx => hx.2).comap_le))
  have hc : Measurable[R] (D.count C) :=
    (count_known D C (t:=t) (fun _ hx => hx.2)).mono le_sup_right le_rfl
  exact (aug_meas (hb'.add hc) he).comap_le

variable [F.IsComplete P] {L : Ω → B}

theorem counts_le : counts D ≤ m := by
  letI : P.IsComplete := Filtration.IsComplete.isComplete_measure F
  exact aug_le (future_le D 0)

theorem observe_counts : Measurable (see (counts D)) := see_meas (counts_le D)

theorem counts_indep (hL : Measurable[F 0] L) : IndepFun L (see (counts D)) P := by
  refine indep_of_indep_of_le (aug_indep (D.future 0)) (hL.comap_le.trans (le_aug P _)) ?_
  exact (view_comap (counts D)).le

abbrev draw (L : Ω → B) (Z : Ω → State) (b : B) :=
  attach P L Z (observe_counts D) b

theorem causal_one {Z : Ω → State} (hL : Measurable[F 0] L) (hZ : Measurable Z)
    (t : ℝ≥0) {S : Set State} (hS : MeasurableSet S)
    (hZS : MeasurableSet[F t] (Z ⁻¹' S)) :
    ∀ᵐ b ∂P.map L, Measurable[F t] (fun ω => draw D L Z b ω S) := by
  let I := counts D ⊓ F t
  letI : MeasurableSpace Ω := m
  let U := observe L (see (counts D))
  let V := observe L (see I)
  let G := MeasurableSpace.comap V inferInstance
  let R := MeasurableSpace.comap U inferInstance
  letI : MeasurableSpace Ω := m
  have hU : Measurable U := (hL.mono (F.le _) le_rfl).prodMk (observe_counts D)
  have hg : G ≤ F t := by
    rw [show G = mB.comap L ⊔ I from view_input L I]
    exact sup_le (hL.comap_le.trans (F.mono bot_le)) inf_le_right
  have hgr : G ≤ R := by
    rw [show G = mB.comap L ⊔ I from view_input L I,
      show R = mB.comap L ⊔ counts D from view_input L _]
    exact sup_le_sup le_rfl inf_le_left
  have hsplit : R ≤ aug P (G ⊔ futureCounts D.count t) := by
    rw [show G = mB.comap L ⊔ I from view_input L I,
      show R = mB.comap L ⊔ counts D from view_input L _]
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
  let forget : View (counts D) → View I := fun x => x
  have hforget : Measurable forget := fun s hs => (show I ≤ counts D from inf_le_left) s hs
  let read := fun u : B × View (counts D) => f (u.1,forget u.2)
  have hread : Measurable read := hf.comp
    (measurable_fst.prodMk (hforget.comp measurable_snd))
  have ha : ∀ᵐ u ∂P.map U, k u = read u := by
    rw [ae_map_iff hU.aemeasurable (measurableSet_eq_fun hk hread)]
    exact he.trans (EventuallyEq.of_eq hf')
  have hu : P.map U = (P.map L).prod (P.map (see (counts D))) :=
    (counts_indep D hL).map_prod_eq_prod_map_map
      (hL.mono (F.le _) le_rfl).aemeasurable (observe_counts D).aemeasurable
  rw [hu] at ha
  filter_upwards [Measure.ae_ae_of_ae_prod ha] with b hb
  have hbk : (fun ω => (draw D L Z b ω).real S) =ᵐ[P] (fun ω => f (b,see I ω)) :=
    ae_of_ae_map (observe_counts D).aemeasurable hb
  have hbf : Measurable[F t] (fun ω => f (b,see I ω)) :=
    hf.comp (measurable_const.prodMk (see_meas inf_le_right))
  have h := (aug_meas hbf hbk).mono (aug_filter F t) le_rfl
  convert h.ennreal_ofReal using 1
  funext ω
  exact (ENNReal.ofReal_toReal (measure_ne_top (draw D L Z b ω) S)).symm

end Mark
end SHEUnified.Group11.Fibre
