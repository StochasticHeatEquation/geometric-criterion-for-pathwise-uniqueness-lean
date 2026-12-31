import Actual.LiftDriver

open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ}
    [IsProbabilityMeasure Q] {J : Filtration ℝ≥0 l} {p : Λ → Ω}
    {a : Stable.Index} {γ : ℝ} {μ : FiniteMeasure ℝ}
    {U : Paths.Process Ω} {u : Paths.Field Ω}

/-- The exact upper and lower future sigma-fields will be joined *before*
taking the right-continuous extension. -/
structure OpenFuture (P : @Measure Ω m) (H : ℝ≥0 → MeasurableSpace Ω) : Prop where
  small : ∀ t, H t ≤ m
  anti : Antitone H
  close : ∀ t, H t ≤ aug P (⨆ s : Ioi t, H s)

variable {H K : ℝ≥0 → MeasurableSpace Ω}

theorem OpenFuture.join (h : OpenFuture P H) (k : OpenFuture P K) :
    OpenFuture P (fun s => H s ⊔ K s) where
  small t := sup_le (h.small t) (k.small t)
  anti := fun _ _ hst => sup_le_sup (h.anti hst) (k.anti hst)
  close t := sup_le
    ((h.close t).trans (aug_mono (iSup_mono fun _ => le_sup_left)))
    ((k.close t).trans (aug_mono (iSup_mono fun _ => le_sup_right)))

theorem OpenFuture.lift (h : OpenFuture P H) (hp : MeasurePreserving p Q P) :
    OpenFuture Q (fun s => (H s).comap p) where
  small t := (MeasurableSpace.comap_mono (h.small t)).trans hp.measurable.comap_le
  anti := fun _ _ hst => MeasurableSpace.comap_mono (h.anti hst)
  close t := by
    rintro _ ⟨A,ha,rfl⟩
    obtain ⟨B,hb,he⟩ := h.close t A ha
    refine ⟨p ⁻¹' B,?_,hp.quasiMeasurePreserving.ae he⟩
    rw [← MeasurableSpace.comap_iSup]
    exact ⟨B,hb,rfl⟩

theorem OpenFuture.right [P.IsComplete] (h : OpenFuture P H)
    (hi : ∀ t, Indep (F t) (H t) P) (t : ℝ≥0) :
    Indep (usual P F t) (H t) P := by
  let G := usual P F t
  letI : MeasurableSpace Ω := m
  have hl (s : Ioi t) : G ≤ aug P (F s) := by
    unfold G usual
    rw [Filtration.rightCont_eq]
    exact iInf_le_of_le s.val (iInf_le_of_le s.property le_rfl)
  have hf (s : Ioi t) : Indep (H s) G P :=
    indep_of_indep_of_le (aug_indep (hi s)).symm (le_aug P _) (hl s)
  have hlim := indep_iSup_of_antitone hf (fun s => h.small s) ((usual P F).le t)
    (fun _ _ hst => h.anti hst)
  exact indep_of_indep_of_le (aug_indep hlim.symm) (le_aug P G) (h.close t)

theorem transported_indep {V T : MeasurableSpace Ω} (hp : @MeasurePreserving Λ Ω l m p Q P)
    (hv : V ≤ m) (ht : T ≤ m) (hi : Indep V T P) :
    Indep (V.comap p) (T.comap p) Q := by
  letI : MeasurableSpace Ω := m
  rw [Indep_iff] at hi ⊢
  rintro _ _ ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩
  rw [← preimage_inter,← Measure.map_apply hp.measurable ((hv A hA).inter (ht B hB)),
    ← Measure.map_apply hp.measurable (hv A hA),← Measure.map_apply hp.measurable (ht B hB),
    hp.map_eq,hi _ _ hA hB]

theorem transported_indepFun {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : Ω → X} {g : Ω → Y} (hp : MeasurePreserving p Q P)
    (hf : Measurable f) (hg : Measurable g) (hi : IndepFun f g P) :
    IndepFun (f ∘ p) (g ∘ p) Q := by
  have h := transported_indep hp hf.comap_le hg.comap_le hi
  rw [MeasurableSpace.comap_comp,MeasurableSpace.comap_comp] at h
  exact h

theorem future_marked (D : MarkedPRM a P F) : OpenFuture P (futureCounts D.count) where
  small := future_le D
  anti := future_anti D
  close t := by
    simpa only [Function.comp_id,MeasurableSpace.comap_id] using
      no_buffer D (MeasurePreserving.id P) t

/-- This is the *unscaled* white noise in the project's normalization.
The factor sqrt(2) remains in the stochastic heat equation. -/
theorem white_error (W : WhiteNoise P F) (A B : NoiseSet) (hb : B.carrier ⊆ A.carrier) :
    Integrable (fun w => (W.value B w - W.value A w)^2) P ∧
    (∫ w, (W.value B w - W.value A w)^2 ∂P) =
      volume.real A.carrier - volume.real B.carrier := by
  have h := W.sum_secondMoment ![B,A] ![(1:ℝ),-1]
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul,neg_one_mul,
    inter_self,show B.carrier ∩ A.carrier = B.carrier from inter_eq_self_of_subset_left hb,
    show A.carrier ∩ B.carrier = B.carrier from inter_eq_self_of_subset_right hb,← sub_eq_add_neg] at h
  have hf : MemLp (fun w => W.value B w - W.value A w) 2 P :=
    (W.secondMoment B).1.sub (W.secondMoment A).1
  refine ⟨hf.integrable_sq,?_⟩
  have he := h.2
  change (∫ w, (W.value B w - W.value A w)^2 ∂P) = _ at he
  rw [he]
  ring

theorem white_approx (W : WhiteNoise P F) (A : NoiseSet) (B : ℕ → NoiseSet)
    (inc : Monotone fun n => (B n).carrier) (cov : (⋃ n, (B n).carrier) = A.carrier) :
    TendstoInMeasure P (fun n => W.value (B n)) atTop (W.value A) := by
  have hv : Tendsto (fun n => volume.real (B n).carrier) atTop
      (𝓝 (volume.real A.carrier)) := by
    have h := tendsto_measure_iUnion_atTop (μ := volume) inc
    rw [cov] at h
    exact (ENNReal.tendsto_toReal A.finiteVolume).comp h
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have h₀ := (tendsto_const_nhds (x := volume.real A.carrier) |>.sub hv).div_const (ε^2)
  rw [sub_self,zero_div] at h₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₀
    (fun _ => measureReal_nonneg) ?_
  intro n
  have sub : (B n).carrier ⊆ A.carrier := (subset_iUnion (fun i => (B i).carrier) n).trans_eq cov
  obtain ⟨hi,he⟩ := white_error W A (B n) sub
  rw [le_div_iff₀ (sq_pos_of_pos hε),mul_comm,← he]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg ε))
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi _)
  intro w hw
  simp only [mem_setOf_eq,Real.norm_eq_abs] at hw
  change ε^2 ≤ (W.value (B n) w - W.value A w)^2
  exact sq_le_sq.mpr (by simpa only [abs_of_pos hε] using hw)

theorem future_white (W : WhiteNoise P F) : OpenFuture P (futureNoise W.value) where
  small t := iSup_le fun A => (W.measurable A.val).comap_le
  anti := fun _ _ h => iSup_le fun A =>
    le_iSup_of_le ⟨A.val,fun _ hp => lt_of_le_of_lt (NNReal.coe_le_coe.mpr h)
      (A.property _ hp)⟩ le_rfl
  close t := by
    obtain ⟨s,hs,ht,hl⟩ := exists_seq_strictAnti_tendsto t
    let G := ⨆ r : Ioi t, futureNoise W.value r
    letI : MeasurableSpace Ω := m
    apply iSup_le
    rintro ⟨A,ha⟩
    let B (n : ℕ) : NoiseSet :=
      ⟨A.carrier ∩ {p | (s n : ℝ) < p.1},
        A.measurable.inter (measurableSet_lt measurable_const measurable_fst),
        fun _ hp => A.nonnegTime _ hp.1,
        ne_top_of_le_ne_top A.finiteVolume (measure_mono inter_subset_left)⟩
    have inc : Monotone fun n => (B n).carrier :=
      fun _ _ h _ hp => ⟨hp.1,lt_of_le_of_lt (NNReal.coe_le_coe.mpr (hs.antitone h)) hp.2⟩
    have cov : (⋃ n, (B n).carrier) = A.carrier := by
      refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
      intro z hz
      obtain ⟨n,hn⟩ := (((NNReal.continuous_coe.tendsto t).comp hl).eventually
        (gt_mem_nhds (ha z hz))).exists
      exact mem_iUnion.mpr ⟨n,hz,hn⟩
    have hm (n : ℕ) : Measurable[G] (W.value (B n)) :=
      Measurable.of_comap_le (le_iSup_of_le (⟨s n,ht n⟩ : Ioi t)
        (le_iSup_of_le ⟨B n,fun _ hp => hp.2⟩ le_rfl))
    obtain ⟨φ,_,hφ⟩ := (white_approx W A B inc cov).exists_seq_tendsto_ae
    apply Measurable.comap_le
    apply aug_meas (Measurable.limsup (fun n => hm (φ n)))
    exact hφ.mono fun _ hw => hw.limsup_eq.symm

def projectWhite (W : WhiteNoise P F) (hp : MeasurePreserving p Q P)
    (past : ∀ t, (F t).comap p ≤ J t)
    (future : ∀ t, Indep (J t) ((futureNoise W.value t).comap p) Q) : WhiteNoise Q J where
  value A := W.value A ∘ p
  measurable A := (W.measurable A).comp hp.measurable
  gaussian n A c := by
    obtain ⟨v,he,hl⟩ := W.gaussian n A c
    refine ⟨v,he,?_⟩
    change Q.map ((fun w => ∑ i, c i * W.value (A i) w) ∘ p) = _
    have hm : Measurable (fun w => ∑ i, c i * W.value (A i) w) :=
      Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (W.measurable _)
    rw [← Measure.map_map hm hp.measurable,hp.map_eq,hl]
  past t A ha := (W.past t A ha).comp (Measurable.of_comap_le (past t))
  future t := by
    have hi := future t
    unfold futureNoise at hi ⊢
    rw [MeasurableSpace.comap_iSup] at hi
    simp_rw [MeasurableSpace.comap_comp] at hi
    exact hi

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.OpenFuture
#print axioms SHEUnified.Group19.Triangle.OpenFuture
#check @SHEUnified.Group19.Triangle.OpenFuture.join
#print axioms SHEUnified.Group19.Triangle.OpenFuture.join
#check @SHEUnified.Group19.Triangle.OpenFuture.lift
#print axioms SHEUnified.Group19.Triangle.OpenFuture.lift
#check @SHEUnified.Group19.Triangle.OpenFuture.right
#print axioms SHEUnified.Group19.Triangle.OpenFuture.right
#check @SHEUnified.Group19.Triangle.transported_indep
#print axioms SHEUnified.Group19.Triangle.transported_indep
#check @SHEUnified.Group19.Triangle.transported_indepFun
#print axioms SHEUnified.Group19.Triangle.transported_indepFun
#check @SHEUnified.Group19.Triangle.future_marked
#print axioms SHEUnified.Group19.Triangle.future_marked
#check @SHEUnified.Group19.Triangle.white_error
#print axioms SHEUnified.Group19.Triangle.white_error
#check @SHEUnified.Group19.Triangle.white_approx
#print axioms SHEUnified.Group19.Triangle.white_approx
#check @SHEUnified.Group19.Triangle.future_white
#print axioms SHEUnified.Group19.Triangle.future_white
#check @SHEUnified.Group19.Triangle.projectWhite
#print axioms SHEUnified.Group19.Triangle.projectWhite
