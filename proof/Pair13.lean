import L13GClosure
import Graph13
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology AnyRank.Stability
namespace AnyRank.Refinement.Cross
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
open OrderChain.Rank (H)
open AnyRank.Coordinate
set_option maxHeartbeats 1200000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {R : Profile} (W : Driver P F R) {s t a b : ℝ≥0}
  {x y : Ω → H} (i j : Fin R.width)

lemma split_term (hsa : s ≤ a) (hat : a ≤ t) (hx : Measurable[F s] x) (hm : MemLp x 2 P) :
    term R W i (hsa.trans hat) x hx hm =
      term R W i hsa x hx hm + term R W i hat x (hx.mono (F.mono hsa) le_rfl) hm := by
  apply Lp.ext
  filter_upwards [term_ae R W i (hsa.trans hat) hx hm,
    Lp.coeFn_add (term R W i hsa x hx hm)
      (term R W i hat x (hx.mono (F.mono hsa) le_rfl) hm),
    term_ae R W i hsa hx hm, term_ae R W i hat (hx.mono (F.mono hsa) le_rfl) hm]
      with ω he hp hl hr
  rw [he,hp,Pi.add_apply,hl,hr,← add_smul]
  unfold inc
  congr 1
  abel

omit [IsProbabilityMeasure P] in
lemma split_slab (hsa : s ≤ a) (hat : a ≤ t) (u : Random P) :
    slab s t u = slab s a u + slab a t u := by
  apply Lp.ext
  filter_upwards [slab_ae s t u,Lp.coeFn_add (slab s a u) (slab a t u),
    slab_ae s a u,slab_ae a t u] with r hh hp hl hr
  rw [hh,hp,Pi.add_apply,hl,hr]
  rcases le_or_gt r (a:ℝ) with h|h
  · simp [Set.indicator,mem_Ioc,h,h.trans (NNReal.coe_le_coe.mpr hat),not_lt.mpr h]
  · simp [Set.indicator,mem_Ioc,h,not_le.mpr h,lt_of_le_of_lt (NNReal.coe_le_coe.mpr hsa) h]

lemma separated (hst : s ≤ t) (hab : a ≤ b) (hta : t ≤ a)
    (hx : Measurable[F s] x) (hm : MemLp x 2 P)
    (hy : Measurable[F a] y) (hn : MemLp y 2 P) :
    ⟪term R W i hst x hx hm,term R W j hab y hy hn⟫ = 0 := by
  have hf : Measurable[F t] (fun ω => inc R W i s t ω • x ω) := by
    have hi := Propagation.right W hst i
    have h₁ := hx.mono (F.mono hst) le_rfl
    let : MeasurableSpace Ω := F t
    exact hi.smul h₁
  exact past_inner R W j hab (hf.mono (F.mono hta) le_rfl)
    (adapted_mem R W i hst hx hm) hy hn

omit [IsProbabilityMeasure P] in
lemma slab_pair (hst : s ≤ t) (u w : Random P) :
    ⟪slab s t u,slab s t w⟫ = ⟪u,w⟫ * ((t:ℝ)-s) := by
  rw [L2.inner_def]
  have e : (∫ r : ℝ, (Ioc (s:ℝ) (t:ℝ)).indicator (fun _ => ⟪u,w⟫) r) =
      ⟪u,w⟫ * ((t:ℝ)-s) := by
    rw [integral_indicator measurableSet_Ioc,setIntegral_const,Real.volume_real_Ioc,
      max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)),smul_eq_mul,mul_comm]
  refine Eq.trans (integral_congr_ae ?_) e
  filter_upwards [slab_ae s t u,slab_ae s t w] with r hu hw
  rw [hu,hw]
  by_cases k : r ∈ Ioc (s:ℝ) (t:ℝ)
  · simp only [indicator_of_mem k]
  simp only [indicator_of_notMem k,inner_zero_right]

lemma same_left_le (hst : s ≤ t) (htb : t ≤ b)
    (hx : Measurable[F s] x) (hm : MemLp x 2 P)
    (hy : Measurable[F s] y) (hn : MemLp y 2 P) :
    ⟪term R W i hst x hx hm,term R W j (hst.trans htb) y hy hn⟫ =
    (if i = j then 1 else 0 : ℝ) * ⟪slab s t (hm.toLp _),slab s b (hn.toLp _)⟫ := by
  rw [split_term W j hst htb hy hn,inner_add_right,
    separated W i j hst htb le_rfl hx hm _ hn,add_zero,
    split_slab hst htb (hn.toLp _),inner_add_right,Refinement.disjoint le_rfl,add_zero,
    terms_inner,slab_pair hst]
  by_cases e : i = j <;> simp [e]

lemma same_left (hst : s ≤ t) (hsb : s ≤ b)
    (hx : Measurable[F s] x) (hm : MemLp x 2 P)
    (hy : Measurable[F s] y) (hn : MemLp y 2 P) :
    ⟪term R W i hst x hx hm,term R W j hsb y hy hn⟫ =
    (if i = j then 1 else 0 : ℝ) * ⟪slab s t (hm.toLp _),slab s b (hn.toLp _)⟫ := by
  rcases le_total t b with h|h
  · exact same_left_le W i j hst h hx hm hy hn
  rw [real_inner_comm, same_left_le W j i hsb h hy hn hx hm,real_inner_comm]
  simp only [eq_comm (a:=j)]

lemma forward (hst : s ≤ t) (hab : a ≤ b) (hsa : s ≤ a)
    (hx : Measurable[F s] x) (hm : MemLp x 2 P)
    (hy : Measurable[F a] y) (hn : MemLp y 2 P) :
    ⟪term R W i hst x hx hm,term R W j hab y hy hn⟫ =
    (if i = j then 1 else 0 : ℝ) * ⟪slab s t (hm.toLp _),slab a b (hn.toLp _)⟫ := by
  rcases le_total t a with h|h
  · rw [separated W i j hst hab h hx hm hy hn,Refinement.disjoint h,mul_zero]
  rw [split_term W i hsa h hx hm,inner_add_left,
    separated W i j hsa hab le_rfl hx hm hy hn,zero_add,
    split_slab hsa h (hm.toLp _),inner_add_left,Refinement.disjoint le_rfl,zero_add]
  exact same_left W i j h hab _ hm hy hn

theorem cell (hst : s ≤ t) (hab : a ≤ b)
    (hx : Measurable[F s] x) (hm : MemLp x 2 P)
    (hy : Measurable[F a] y) (hn : MemLp y 2 P) :
    ⟪term R W i hst x hx hm,term R W j hab y hy hn⟫ =
    (if i = j then 1 else 0 : ℝ) * ⟪slab s t (hm.toLp _),slab a b (hn.toLp _)⟫ := by
  rcases le_total s a with h|h
  · exact forward W i j hst hab h hx hm hy hn
  rw [real_inner_comm, forward W j i hab hst h hy hn hx hm,real_inner_comm]
  simp only [eq_comm (a:=j)]

variable (d : Sample R P F s t) (e : Sample R P F a b)

theorem cross_update (k l : ℕ) :
    ⟪update d W k, update e W l⟫ =
    ∑ i, ⟪slab (d.time k) (d.time (k+1)) ((d.mem k i).toLp _),
      slab (e.time l) (e.time (l+1)) ((e.mem l i).toLp _)⟫ := by
  rw [update,update,sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum,Finset.sum_eq_single i]
  · unfold component
    rw [cell,ite_eq_left rfl,one_mul]
  · intro j _ hji
    unfold component
    rw [cell,ite_eq_right (Ne.symm hji),zero_mul]
  · exact fun h => (h hi).elim

theorem cross_value : ⟪value d W, value e W⟫ = ∑ i, ⟪input d i, input e i⟫ := by
  rw [value,value,sum_inner]
  simp_rw [inner_sum,cross_update,input,sum_inner,inner_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro k hk
  exact Finset.sum_comm

theorem distance_sq :
    dist (value d W) (value e W) ^ 2 =
      ∑ i, dist (input d i) (input e i) ^ 2 := by
  simp_rw [dist_eq_norm,norm_sub_sq_real]
  rw [equality d W,equality e W,cross_value,Finset.mul_sum]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem pair_iso :
    V20.Graph.PairIso (fun d : Sample R P F s t => input d)
      (fun d => value d W) := fun d e => distance_sq W d e

theorem ito_distance {c k : Fin R.width → Time P} {v w : Ω → H}
    (hv : Ito R W s t c v) (hw : Ito R W s t k w) :
    dist (hv.mem.toLp _) (hw.mem.toLp _) =
      Real.sqrt (∑ i, dist (c i) (k i) ^ 2) :=
  V20.Graph.isometry (pair_iso (s:=s) (t:=t) W) hv.approx hw.approx

theorem ito_unique {c : Fin R.width → Time P} {v w : Ω → H}
    (hv : Ito R W s t c v) (hw : Ito R W s t c w) : v =ᵐ[P] w := by
  have h : hv.mem.toLp _ = hw.mem.toLp _ :=
    V20.Graph.unique (pair_iso (s:=s) (t:=t) W) hv.approx hw.approx
  exact hv.mem.coeFn_toLp.symm.trans (h ▸ hw.mem.coeFn_toLp)

theorem from_steps {c : Fin R.width → Time P}
    (d : ℕ → Sample R P F s t)
    (hc : ∀ i, Tendsto (fun n => input (d n) i) atTop (𝓝 (c i))) :
    ∃ y : Random P, V20.Graph.Represents (fun e : Sample R P F s t => input e)
      (fun e => value e W) c y :=
  V20.Graph.lift (pair_iso W) (d:=d) hc

#print axioms cell
#print axioms distance_sq
#print axioms pair_iso
#print axioms ito_distance
#print axioms ito_unique
#print axioms from_steps

def observed (d : Sample R P F s t) (ω : Ω) :=
  ∑ k ∈ Finset.range d.N, ∑ i, inc R W i (d.time k) (d.time (k+1)) ω • d.b k i ω

lemma observed_meas (d : Sample R P F s t) :
    Measurable[F t] (observed W d) := by
  have h (k : ℕ) (hk : k ∈ Finset.range d.N) (i : Fin R.width) :
      Measurable[F t] (fun ω => inc R W i (d.time k) (d.time (k+1)) ω • d.b k i ω) := by
    have he : d.time (k+1) ≤ t := (d.mono (Finset.mem_range.mp hk)).trans d.last.le
    have hi := (Propagation.right W (step d k) i).mono (F.mono he) le_rfl
    have hb := (d.adapted k i).mono (F.mono ((step d k).trans he)) le_rfl
    let : MeasurableSpace Ω := F t
    exact hi.smul hb
  let : MeasurableSpace Ω := F t
  exact Finset.measurable_fun_sum _ fun k hk =>
    Finset.measurable_fun_sum _ fun i _ => h k hk i

theorem ito_of_steps {c : Fin R.width → Time P}
    (d : ℕ → Sample R P F s t)
    (hc : ∀ i, Tendsto (fun n => input (d n) i) atTop (𝓝 (c i))) :
    ∃ v, Ito R W s t c v := by
  obtain ⟨y,e,he,hy⟩ := from_steps W d hc
  obtain ⟨k,_,hk⟩ := (tendstoInMeasure_of_tendsto_Lp hy).exists_seq_tendsto_ae
  have ht : ∀ᵐ ω ∂P, Tendsto (fun n => observed W (e (k n)) ω) atTop (𝓝 (y ω)) := by
    filter_upwards [hk,ae_all_iff.mpr (fun n => read (e (k n)) W)] with ω hω hr
    exact hω.congr' (Eventually.of_forall hr)
  let A := {ω | Tendsto (fun n => observed W (e (k n)) ω) atTop (𝓝 (y ω))}
  have hn : P Aᶜ = 0 := ht
  have ha : MeasurableSet[F t] A := by
    have hm : MeasurableSet[F t] Aᶜ :=
      Filtration.IsComplete.measurableSet_of_null hn t
    simpa using hm.compl
  let v := A.indicator (fun ω => y ω)
  have hv : Measurable[F t] v := by
    have hm (n : ℕ) : Measurable[F t] (A.indicator (observed W (e (k n)))) :=
      (observed_meas W _).indicator ha
    let : MeasurableSpace Ω := F t
    apply measurable_of_tendsto_metrizable hm
    apply tendsto_pi_nhds.mpr
    intro ω
    by_cases h : ω ∈ A
    · simp only [v,indicator_of_mem h]
      exact h
    simp only [v,indicator_of_notMem h]
    exact tendsto_const_nhds
  have eq : ⇑y =ᵐ[P] v := by
    filter_upwards [ht] with ω h
    exact (indicator_of_mem (show ω ∈ A from h) _).symm
  have hm := (Lp.memLp y).ae_eq eq
  refine ⟨v,hv,hm,e,he,?_⟩
  have h : hm.toLp _ = y := Lp.ext (hm.coeFn_toLp.trans eq.symm)
  rw [h]
  exact hy

#print axioms ito_of_steps
end AnyRank.Refinement.Cross

