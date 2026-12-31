import JointTransport.CoreBase

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.JointTransport
open Stable Couple Local16.Strong
open G23.JointLaw (path path_meas path_agrees)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

universe v u
variable {Ω : Type u} {B : Type v} [m : MeasurableSpace Ω] [c : MeasurableSpace B]
    {P : Measure Ω} {R : Measure B} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {F : Filtration ℝ≥0 m} {H : Filtration ℝ≥0 c} {p : Ω → B}
    {α γ : ℝ} {a : Index} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u₀ : Paths.Field Ω}
    {W : WhiteNoise P F} {D : MarkedPRM a P F}

attribute [local instance] Stamp.state_polish

/- Encode the full random measure by finite pieces. Countably many
finite-intensity windows suffice for simultaneous recovery of N itself. -/
def finiteTrim (M : Measure ℝ) : FiniteMeasure ℝ :=
  ⟨if M univ < ∞ then M else 0,⟨by
    split
    · assumption
    · simp⟩⟩

theorem finiteTrim_meas : Measurable finiteTrim := by
  have h : Measurable (fun M : Measure ℝ => if M univ < ∞ then M else 0) :=
    Measurable.ite (measurableSet_lt (Measure.measurable_coe MeasurableSet.univ)
      measurable_const) measurable_id measurable_const
  exact h.subtype_mk (h:=fun M => (finiteTrim M).property)

def piece (a : Index) (n : ℕ) : Window a :=
  ⟨disjointed JumpBoxes.box n, MeasurableSet.disjointed JumpBoxes.meas_box n,
    ne_top_of_le_ne_top (JumpBoxes.finite_box a n) (measure_mono (disjointed_subset _ _))⟩

def encodeMarks (D : MarkedPRM a P F) (w : Ω) (n : ℕ) : FiniteMeasure ℝ :=
  finiteTrim (((D.N w).restrict (piece a n).carrier).map (embeddingReal Point))

theorem encodeMarks_meas (D : MarkedPRM a P F) : Measurable (encodeMarks D) := by
  refine measurable_pi_iff.mpr fun n => finiteTrim_meas.comp
    ((Measure.measurable_map _ (measurableEmbedding_embeddingReal Point).measurable).comp
      (Measure.measurable_of_measurable_coe (fun w => (D.N w).restrict (piece a n).carrier) ?_))
  intro s hs
  simp_rw [Measure.restrict_apply hs]
  exact D.eval _ (hs.inter (piece a n).measurable)

def decodeMarks (x : ℕ → FiniteMeasure ℝ) : Measure Point :=
  Measure.sum fun n => (x n : Measure ℝ).map (measurableEmbedding_embeddingReal Point).invFun

theorem decodeMarks_meas : Measurable decodeMarks := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  unfold decodeMarks
  simp_rw [Measure.sum_apply _ hs]
  have h : Measurable (fun M : FiniteMeasure ℝ => (M : Measure ℝ)) := measurable_subtypeVal
  refine Measurable.tsum fun n => ?_
  exact (Measure.measurable_coe hs).comp
    ((Measure.measurable_map _ (measurableEmbedding_embeddingReal Point).measurable_invFun).comp
    (h.comp (measurable_pi_apply n)))

theorem decode_encode_marks (D : MarkedPRM a P F) :
    decodeMarks ∘ encodeMarks D =ᵐ[P] D.N := by
  have hf := measurableEmbedding_embeddingReal Point
  filter_upwards [ae_all_iff.mpr (fun n => D.version (piece a n)), JumpBoxes.cover D] with w hw hc
  have h (n : ℕ) : ((encodeMarks D w n : Measure ℝ).map hf.invFun) =
      (D.N w).restrict (disjointed JumpBoxes.box n) := by
    let M := (D.N w).restrict (piece a n).carrier
    have hm : (M.map (embeddingReal Point)) univ < ∞ := by
      rw [hf.map_apply,preimage_univ]
      unfold M
      rw [Measure.restrict_apply_univ,hw n]
      simp
    change (if (M.map (embeddingReal Point)) univ < ∞ then
        M.map (embeddingReal Point) else (0 : Measure ℝ)).map hf.invFun = M
    rw [if_pos hm,Measure.map_map hf.measurable_invFun hf.measurable,
      hf.leftInverse_invFun.id,Measure.map_id]
  change (Measure.sum fun n => (encodeMarks D w n : Measure ℝ).map hf.invFun) = D.N w
  simp_rw [h]
  rw [← Measure.restrict_iUnion (disjoint_disjointed JumpBoxes.box)
    (MeasurableSet.disjointed JumpBoxes.meas_box), iUnion_disjointed,
    Measure.restrict_eq_self_of_ae_mem hc]

def imageMarkAE (D : MarkedPRM a P F) (hp : MeasurePreserving p P R)
    (hpast : ∀ t, @Measurable Ω B (F t) (H t) p)
    (Z : B → MarkSignal a) (hm : Measurable Z) (hn : (fun w => (Z (p w)).1) =ᵐ[P] D.N)
    (he : ∀ A, (fun w => (Z (p w)).2 A) =ᵐ[P] D.count A)
    (ha : ∀ (t : ℝ≥0) (A : Window a), (∀ u ∈ A.carrier, u.1 ≤ t) → Measurable[H t] (fun z => (Z z).2 A)) :
    MarkedPRM a R H where
  N z := (Z z).1
  eval S hS := (Measure.measurable_coe hS).comp hm.fst
  count A z := (Z z).2 A
  measurable A := (measurable_pi_apply A).comp hm.snd
  version A := by
    refine reflect_ae hp (measurableSet_eq_fun ((Measure.measurable_coe A.measurable).comp hm.fst)
      ((measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp
        ((measurable_pi_apply A).comp hm.snd))) ?_
    filter_upwards [hn,he A,D.version A] with w h1 h2 h3
    simp only [h1,h2,h3]
  law A := by
    have h : Measurable (fun z => (Z z).2 A) := (measurable_pi_apply A).comp hm.snd
    rw [← hp.map_eq, Measure.map_map h hp.measurable]
    rw [← D.law A]
    exact Measure.map_congr (he A)
  disjoint n A hd := by
    have h (i : Fin n) : Measurable (fun z => (Z z).2 (A i)) :=
      (measurable_pi_apply (A i)).comp hm.snd
    have hf (i : Fin n) : R.map (fun z => (Z z).2 (A i)) = P.map (D.count (A i)) := by
      rw [← hp.map_eq,Measure.map_map (h i) hp.measurable]
      exact Measure.map_congr (he (A i))
    have hj : Measurable (fun z i => (Z z).2 (A i)) := measurable_pi_iff.mpr h
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (h i).aemeasurable)).mpr
    simp only [hf]
    rw [← (D.disjoint n A hd).map_fun_eq_pi_map (fun i => (D.measurable (A i)).aemeasurable),
      ← hp.map_eq,Measure.map_map hj hp.measurable]
    apply Measure.map_congr
    filter_upwards [ae_all_iff.mpr fun i => he (A i)] with w hw
    exact funext hw
  past := ha
  future t := by
    refine indep_image hp (H.le t) ?_ ?_
    · unfold futureCounts
      exact iSup_le fun A => ((measurable_pi_apply A.val).comp hm.snd).comap_le
    refine indep_of_indep_of_le_left ?_ (hpast t).comap_le
    unfold futureCounts
    simp only [MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp]
    exact indep_versions (fun i => he i.val) (D.future t)

variable [F.IsComplete P] [F.IsRightContinuous]

theorem core_mark_driver (D : MarkedPRM a P F) (hd : Paths.WeakData P F α μ X u₀) :
    ∃ (B : Type v) (_ : MeasurableSpace B) (R : Measure B) (_ : IsProbabilityMeasure R)
      (H : Filtration ℝ≥0 (inferInstance : MeasurableSpace B)) (_ : H.IsComplete R)
      (_ : H.IsRightContinuous) (p : Ω → B) (x : B → Cad) (J : MarkedPRM a R H),
      Core R ∧ MeasurePreserving p P R ∧ (∀ t, @Measurable Ω B (F t) (H t) p) ∧
      Measurable x ∧ Adapted H (track x) ∧ x ∘ p =ᵐ[P] path μ X ∧
      J.N ∘ p =ᵐ[P] D.N ∧ (∀ A, (fun w => J.count A (p w)) =ᵐ[P] D.count A) := by
  obtain ⟨B,c,R,hR,H,hc,hr,p,x,Z,hco,hp,hp',hx,had,he,hZ,hU,hpast⟩ :=
    canonical_core.{v} hd (encodeMarks_meas D)
  let N := decodeMarks ∘ Z
  let S : B → MarkSignal a := fun z => (N z,fun A => ⌊(N z A.carrier).toReal⌋₊)
  have hN : Measurable N := decodeMarks_meas.comp hZ
  have hS : Measurable S := hN.prodMk (measurable_pi_iff.mpr fun A =>
    ((Measure.measurable_coe A.measurable).comp hN).ennreal_toReal.nat_floor)
  have hn : (fun w => (S (p w)).1) =ᵐ[P] D.N := by
    simp only [S,N,Function.comp_def,hU]
    exact decode_encode_marks D
  have hs (A : Window a) : (fun w => (S (p w)).2 A) =ᵐ[P] D.count A := by
    filter_upwards [hn,D.version A] with w h1 h2
    change N (p w) = D.N w at h1
    simp [S,h1,h2]
  let J := imageMarkAE D hp hp' S hS hn hs (fun t A ht => hpast _ t
    ((measurable_pi_apply A).comp hS.snd) (past_version (D.past t A ht) (hs A)))
  refine ⟨B,c,R,hR,H,hc,hr,p,x,J,hco,hp,hp',hx,had,?_,hn,hs⟩
  filter_upwards [he,path_agrees hd] with w hw hw'
  exact Subtype.ext (funext fun t => (hw t).trans (hw' t).symm)

end Unified.JointTransport

#check @Unified.JointTransport.finiteTrim_meas
#print axioms Unified.JointTransport.finiteTrim_meas
#check @Unified.JointTransport.encodeMarks_meas
#print axioms Unified.JointTransport.encodeMarks_meas
#check @Unified.JointTransport.decodeMarks_meas
#print axioms Unified.JointTransport.decodeMarks_meas
#check @Unified.JointTransport.decode_encode_marks
#print axioms Unified.JointTransport.decode_encode_marks
#check @Unified.JointTransport.imageMarkAE
#print axioms Unified.JointTransport.imageMarkAE
#check @Unified.JointTransport.core_mark_driver
#print axioms Unified.JointTransport.core_mark_driver
