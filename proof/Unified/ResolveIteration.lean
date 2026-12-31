import Unified.ResolveMarginal

/-! Finite-observation iteration from the archived consumer
evidence/holder/Iteration.lean, now applied to the proved state kernels.
Equality of trajectory laws uses the product σ-algebra on the time index. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift.StateLaw

abbrev E := FiniteMeasure ℝ
abbrev Trajectory := ℝ≥0 → E

universe w
variable {Ω Ω' : Type w} [m : MeasurableSpace Ω] [m' : MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 m'} [F.IsComplete P] [G.IsComplete Q]
    {ξ : Ω → E} {η : Ω' → E} {X : Paths.Process Ω} {Y : Paths.Process Ω'}
    {u : Paths.Field Ω} {v : Paths.Field Ω'} {a b γ : ℝ}
    {K : ℝ≥0 → Kernel E E} [∀ t, IsMarkovKernel (K t)]

/-- Off the prescribed observations use the time-zero state. -/
def sample (J : Finset ℝ≥0) (X : Paths.Process Ω) (ω : Ω) : Trajectory :=
  fun r => if r ∈ J then X r ω else X 0 ω

def extendAt (t : ℝ≥0) (z : Trajectory × E) : Trajectory :=
  fun r => if r = t then z.2 else z.1 r

theorem meas_extendAt (t : ℝ≥0) : Measurable (extendAt t) := by
  apply measurable_pi_iff.mpr
  intro r
  by_cases h : r = t
  · simpa only [extendAt,ite_eq_left h] using (measurable_snd : Measurable (Prod.snd : Trajectory × E → E))
  · simp only [extendAt,ite_eq_right h]
    exact (measurable_pi_apply r).comp measurable_fst

theorem meas_sample (h : Adapted F X) (J : Finset ℝ≥0) :
    Measurable[F (J.sup id)] (sample J X) := by
  refine @Measurable.of_eval Ω _ _ (F (J.sup id)) _ _ ?_
  intro r
  by_cases hr : r ∈ J
  · simp only [sample,ite_eq_left hr]
    exact (h r).mono (F.mono (Finset.le_sup (f:=id) hr)) le_rfl
  · simp only [sample,ite_eq_right hr]
    exact (h 0).mono (F.mono bot_le) le_rfl

omit m in
theorem read_last (J : Finset ℝ≥0) (ω : Ω) : sample J X ω (J.sup id) = X (J.sup id) ω := by
  rcases J.eq_empty_or_nonempty with rfl|h
  · simp [sample]
  · have hm : J.sup id ∈ J := by simpa using (Finset.sup_mem_of_nonempty (f:=id) h)
    exact ite_eq_left hm

variable {B : Set Ω} {C : Set Ω'}

/-- The observed law changes by an ordinary conditioning of the past.
The stochastic equation is used on the original usual filtration. -/
theorem joint {S : Type*} [MeasurableSpace S] {Z : Ω → S} {f : S → E}
    {s t : ℝ≥0} (h : RandomPaths P F a ξ X u)
    (hk : Transition P F X t (K t))
    (hB : MeasurableSet[F 0] B) (hz : Measurable[F s] Z)
    (hf : Measurable f) (he : X s = f ∘ Z) :
    P[|B].map (fun ω => (Z ω,X (s+t) ω)) =
      P[|B].map Z ⊗ₘ (K t).comap f hf := by
  rw [ProbabilityTheory.cond,Measure.map_smul,Measure.map_smul,Measure.compProd_smul_left]
  congr 1
  have hm := hz.mono (F.le _) le_rfl
  have hy := (h.adapted (s+t)).mono (F.le _) le_rfl
  apply Measure.ext_prod
  intro A D hA hD
  rw [Measure.map_apply (hm.prodMk hy) (hA.prod hD),Measure.compProd_apply_prod hA hD,
    setLIntegral_map hA (((K t).comap f hf).measurable_coe hD) hm,mk_preimage_prod,
    Measure.restrict_apply ((hm hA).inter (hy hD)),inter_right_comm,
    Measure.restrict_restrict (hm hA)]
  have hb : MeasurableSet[(isStoppingTime_const F s).measurableSpace] (Z ⁻¹' A ∩ B) := by
    rw [IsStoppingTime.measurableSpace_const]
    exact (hz hA).inter (F.mono bot_le _ hB)
  have ee := Transition.event (τ:=fun _ => s) (isStoppingTime_const F s) hk h hb hD
  change P ((Z ⁻¹' A ∩ B) ∩ X (s+t) ⁻¹' D) =
    ∫⁻ ω in Z ⁻¹' A ∩ B, K t (X s ω) D ∂P at ee
  rw [he] at ee
  exact ee
  · exact (hz.mono (F.le _) le_rfl).aemeasurable
  · exact ((hz.mono (F.le _) le_rfl).prodMk ((h.adapted _).mono (F.le _) le_rfl)).aemeasurable

theorem step (h : RandomPaths P F a ξ X u)
    (hk : ∀ t, 0 < t → Transition P F X t (K t))
    (hB : MeasurableSet[F 0] B) {t : ℝ≥0} {J : Finset ℝ≥0} (ht : J.sup id < t) :
    P[|B].map (sample (insert t J) X) =
      (P[|B].map (sample J X) ⊗ₘ (K (t-J.sup id)).comap
        (fun z : Trajectory => z (J.sup id)) (measurable_pi_apply _)).map (extendAt t) := by
  let s := J.sup id
  have hm := meas_sample h.adapted J
  have he := joint (s:=s) (t:=t-s) (K:=K) h (hk (t-s) (tsub_pos_of_lt ht)) hB hm
    (f:=fun z : Trajectory => z s) (measurable_pi_apply _) (funext fun ω => (read_last J ω).symm)
  rw [add_tsub_cancel_of_le (show s ≤ t from ht.le)] at he
  rw [← he,Measure.map_map (meas_extendAt t)
    ((hm.mono (F.le _) le_rfl).prodMk ((h.adapted t).mono (F.le _) le_rfl))]
  congr 1
  funext ω r
  by_cases hr : r = t <;> simp [sample,extendAt,hr]

omit m in
theorem sample_zero (J : Finset ℝ≥0) (X : Paths.Process Ω) :
    sample (insert 0 J) X = sample J X := by
  funext ω r
  by_cases hr : r = 0 <;> simp [sample,hr]

theorem observed (h : RandomPaths P F a ξ X u) (h' : RandomPaths Q G b η Y v)
    (hk : ∀ t, 0 < t → Transition P F X t (K t))
    (hk' : ∀ t, 0 < t → Transition Q G Y t (K t))
    (hB : MeasurableSet[F 0] B) (hC : MeasurableSet[G 0] C)
    (hi : P[|B].map ξ = Q[|C].map η) (J : Finset ℝ≥0) :
    P[|B].map (sample J X) = Q[|C].map (sample J Y) := by
  induction J using Finset.induction_on_max with
  | empty =>
    have h1 : P[|B] ≪ P := cond_absolutelyContinuous
    have h2 : Q[|C] ≪ Q := cond_absolutelyContinuous
    have he : P[|B].map (X 0) = Q[|C].map (Y 0) :=
      (Measure.map_congr (h1.ae_le h.initial)).trans (hi.trans (Measure.map_congr (h2.ae_le h'.initial)).symm)
    let f : E → Trajectory := fun x _ => x
    have hf : Measurable f := measurable_pi_iff.mpr fun _ => measurable_id
    have hh := congrArg (Measure.map f) he
    rw [Measure.map_map hf ((h.adapted 0).mono (F.le _) le_rfl),
      Measure.map_map hf ((h'.adapted 0).mono (G.le _) le_rfl)] at hh
    unfold sample
    simpa only [Finset.notMem_empty,ite_false,Function.comp_def,f] using hh
  | insert t J lt ih =>
    rcases eq_or_lt_of_le (bot_le : (0:ℝ≥0) ≤ t) with he|ht
    · change (0:ℝ≥0) = t at he
      rw [← he,sample_zero,sample_zero,ih]
    have hl : J.sup id < t := (Finset.sup_lt_iff ht).mpr lt
    rw [step h hk hB hl,step h' hk' hC hl,ih]

theorem under_event (h : RandomPaths P F a ξ X u) (h' : RandomPaths Q G b η Y v)
    (hk : ∀ t, 0 < t → Transition P F X t (K t))
    (hk' : ∀ t, 0 < t → Transition Q G Y t (K t))
    (hB : MeasurableSet[F 0] B) (hC : MeasurableSet[G 0] C)
    (hi : P[|B].map ξ = Q[|C].map η) :
    P[|B].map (fun ω t => X t ω) = Q[|C].map (fun ω t => Y t ω) := by
  have : IsFiniteMeasure P[|B] := by
    by_cases hb : P B = 0
    · simp [ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr hb]
      infer_instance
    · have := cond_isProbabilityMeasure hb
      infer_instance
  apply IsProjectiveLimit.unique (P := fun J : Finset ℝ≥0 => P[|B].map (fun ω (j : J) => X j.val ω))
  · intro J
    rw [Measure.map_map (Finset.measurable_restrict J)
      (measurable_pi_iff.mpr fun t => (h.adapted t).mono (F.le _) le_rfl)]
    rfl
  · intro J
    have he := congrArg (Measure.map (J.restrict (π:=fun _ => E))) (observed h h' hk hk' hB hC hi J)
    rw [Measure.map_map (Finset.measurable_restrict J)
      ((meas_sample h.adapted J).mono (F.le _) le_rfl),
      Measure.map_map (Finset.measurable_restrict J)
      ((meas_sample h'.adapted J).mono (G.le _) le_rfl)] at he
    rw [Measure.map_map (Finset.measurable_restrict J)
      (measurable_pi_iff.mpr fun t => (h'.adapted t).mono (G.le _) le_rfl)]
    have hs (j : J) : j.val ∈ J := j.property
    simpa only [Function.comp_def,Finset.restrict_def,sample,hs,ite_true] using he.symm

theorem state_process (h : RandomPaths P F a ξ X u) (h' : RandomPaths Q G b η Y v)
    (hk : ∀ t, 0 < t → Transition P F X t (K t))
    (hk' : ∀ t, 0 < t → Transition Q G Y t (K t))
    (hi : P.map ξ = Q.map η) :
    P.map (fun ω t => X t ω) = Q.map (fun ω t => Y t ω) := by
  simpa only [cond_univ] using under_event h h' hk hk' MeasurableSet.univ MeasurableSet.univ
    (by simpa only [cond_univ] using hi)

variable [F.IsRightContinuous] [G.IsRightContinuous]

theorem white {W : SheTheorem.WhiteNoise P F} {V : SheTheorem.WhiteNoise Q G}
    (h : WhiteStart W γ ξ X u) (h' : WhiteStart V γ η Y v)
    (hi : P.map ξ = Q.map η) :
    P.map (fun ω t => X t ω) = Q.map (fun ω t => Y t ω) :=
  state_process (K:=whiteKernel.{w} h.1.admissible) h.1.paths h'.1.paths (fun t _ => h.state_transition t)
    (fun t _ => h'.state_transition t) hi

theorem jump {d : Stable.Index} {D : Stable.MarkedPRM d P F} {N : Stable.MarkedPRM d Q G}
    (h : JumpStart D γ ξ X u) (h' : JumpStart N γ η Y v)
    (hi : P.map ξ = Q.map η) :
    P.map (fun ω t => X t ω) = Q.map (fun ω t => Y t ω) :=
  state_process (K:=jumpKernel.{w} (b:=d) h.1.admissible) h.1.paths h'.1.paths (fun t _ => h.state_transition t)
    (fun t _ => h'.state_transition t) hi

variable {τ : Ω → ℝ≥0} {σ : Ω' → ℝ≥0}
  (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
  (hσ : IsStoppingTime G (fun ω => (σ ω : WithTop ℝ≥0)))

theorem white_after {W : SheTheorem.WhiteNoise P F} {V : SheTheorem.WhiteNoise Q G}
    (h : WhiteStart W γ ξ X u) (h' : WhiteStart V γ η Y v)
    (hB : MeasurableSet[hτ.measurableSpace] B) (hC : MeasurableSet[hσ.measurableSpace] C)
    (hi : P[|B].map (state τ X) = Q[|C].map (state σ Y)) :
    P[|B].map (fun ω t => X (τ ω+t) ω) = Q[|C].map (fun ω t => Y (σ ω+t) ω) :=
  under_event (K:=whiteKernel.{w} h.1.admissible) (h.restart hτ).1.paths (h'.restart hσ).1.paths
    (fun t _ => (h.restart hτ).state_transition t)
    (fun t _ => (h'.restart hσ).state_transition t)
    (past_zero hτ hB) (past_zero hσ hC) hi

theorem jump_after {d : Stable.Index} {D : Stable.MarkedPRM d P F} {N : Stable.MarkedPRM d Q G}
    (h : JumpStart D γ ξ X u) (h' : JumpStart N γ η Y v)
    (hB : MeasurableSet[hτ.measurableSpace] B) (hC : MeasurableSet[hσ.measurableSpace] C)
    (hi : P[|B].map (state τ X) = Q[|C].map (state σ Y)) :
    P[|B].map (fun ω t => X (τ ω+t) ω) = Q[|C].map (fun ω t => Y (σ ω+t) ω) :=
  under_event (K:=jumpKernel.{w} (b:=d) h.1.admissible) (h.restart hτ).1.paths (h'.restart hσ).1.paths
    (fun t _ => (h.restart hτ).state_transition t)
    (fun t _ => (h'.restart hσ).state_transition t)
    (past_zero hτ hB) (past_zero hσ hC) hi

theorem gaussian_solution {W : SheTheorem.WhiteNoise P F} {V : SheTheorem.WhiteNoise Q G}
    {μ : E} (h : Gaussian.Solution W γ μ X u) (h' : Gaussian.Solution V γ μ Y v) :
    P.map (fun ω t => X t ω) = Q.map (fun ω t => Y t ω) :=
  white (white_start_iff.mp h).2 (white_start_iff.mp h').2 (by simp)

theorem stable_solution {d : Stable.Index} {D : Stable.MarkedPRM d P F} {N : Stable.MarkedPRM d Q G}
    {μ : E} (h : Stable.LocalSolution D γ μ X u) (h' : Stable.LocalSolution N γ μ Y v) :
    P.map (fun ω t => X t ω) = Q.map (fun ω t => Y t ω) :=
  jump (jump_start_iff.mp h).2 (jump_start_iff.mp h').2 (by simp)

end Unified.Shift.StateLaw
#print axioms Unified.Shift.StateLaw.white
#print axioms Unified.Shift.StateLaw.jump
#print axioms Unified.Shift.StateLaw.white_after
#print axioms Unified.Shift.StateLaw.jump_after
#print axioms Unified.Shift.StateLaw.gaussian_solution
#print axioms Unified.Shift.StateLaw.stable_solution
