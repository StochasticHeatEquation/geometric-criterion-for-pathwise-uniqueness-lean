import Unified.Theory14.EventMeasure

open MeasureTheory Set Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Events

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {L : Ω → List Point}

theorem measurable_list {V : Type*} [MeasurableSpace V] {f : List Point → V}
    (h : ∀ n : ℕ, Measurable (fun v : Fin n → Point => f (List.ofFn v))) : Measurable f :=
  fun _ hs n => h n hs

theorem length_meas : Measurable (List.length (α := Point)) :=
  measurable_list fun n => by simp only [List.length_ofFn]; exact measurable_const

def nth (i : ℕ) (l : List Point) : Point := l[i]?.getD 0

theorem nth_meas (i : ℕ) : Measurable (nth i) := by
  apply measurable_list
  intro n
  by_cases h : i < n
  · simp only [nth,List.getElem?_ofFn,h,dite_eq_left,Option.getD_some]
    exact measurable_pi_apply _
  · simp only [nth,List.getElem?_ofFn,h]
    exact measurable_const

/-- A measurable random word can be passed to any jointly measurable
operation on each fixed-length stratum. -/
theorem apply_meas (hL : Measurable L) {f : Ω → List Point → E}
    (hf : ∀ n : ℕ, Measurable (fun z : Ω × (Fin n → Point) => f z.1 (List.ofFn z.2))) :
    Measurable (fun ω => f ω (L ω)) := by
  let v (n : ℕ) (ω : Ω) (i : Fin n) := nth i.val (L ω)
  have hv (n : ℕ) : Measurable (v n) :=
    measurable_pi_iff.mpr fun i => (nth_meas i.val).comp hL
  have he (ω : Ω) (n : ℕ) (h : (L ω).length = n) : List.ofFn (v n ω) = L ω := by
    subst n
    have e : v (L ω).length ω = (L ω).get := by
      funext i
      simp [v,nth]
    rw [e,List.ofFn_get]
  intro S hS
  have e : (fun ω => f ω (L ω)) ⁻¹' S =
      ⋃ n : ℕ, {ω | (L ω).length = n} ∩
        {ω | f ω (List.ofFn (v n ω)) ∈ S} := by
    ext ω
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    exact ⟨fun h => ⟨_,rfl,by rwa [he ω _ rfl]⟩,
      fun ⟨n,h,g⟩ => by rwa [he ω n h] at g⟩
  rw [e]
  exact MeasurableSet.iUnion fun n =>
    (measurableSet_eq_fun (length_meas.comp hL) measurable_const).inter
      (((hf n).comp (measurable_id.prodMk (hv n))) hS)

theorem cons_meas {p : Ω → Point} (hp : Measurable p) (hL : Measurable L) :
    Measurable (fun ω => p ω :: L ω) := by
  apply apply_meas (f := fun ω l => p ω :: l) hL
  intro n
  let v (z : Ω × (Fin n → Point)) : Fin (n+1) → Point := Fin.cons (p z.1) z.2
  have hv : Measurable v := by
    apply measurable_pi_iff.mpr
    intro i
    cases i using Fin.cases <;> simp [v] <;> fun_prop
  have hw : Measurable (fun w : Fin (n+1) → Point => List.ofFn w) := fun _ h => h _
  simpa [Function.comp_def,v,List.ofFn_succ] using hw.comp hv

open Classical in
def select (Q : Set Point) (l : List Point) := l.filter (fun p => decide (p ∈ Q))

theorem select_meas (hL : Measurable L) {Q : Ω → Set Point}
    (hQ : MeasurableSet {z : Ω × Point | z.2 ∈ Q z.1}) :
    Measurable (fun ω => select (Q ω) (L ω)) := by
  classical
  apply apply_meas (f := fun ω => select (Q ω)) hL
  intro n
  induction n with
  | zero => simp only [List.ofFn_zero,select,List.filter_nil]; exact measurable_const
  | succ n ih =>
    let V := Ω × (Fin (n+1) → Point)
    have h0 : Measurable (fun z : V => z.2 0) := by unfold V; fun_prop
    have h1 : Measurable (fun z : V => (z.1,fun i : Fin n => z.2 i.succ)) := by
      unfold V; fun_prop
    have ht := ih.comp h1
    have hq : MeasurableSet {z : V | z.2 0 ∈ Q z.1} := (measurable_fst.prodMk h0) hQ
    simpa only [select,List.ofFn_succ,List.filter_cons,decide_eq_true_eq,Function.comp_def]
      using Measurable.ite hq (cons_meas h0 ht) ht

theorem Records.select {μ : Measure Point} {A : Set Point} {l : List Point}
    (h : Records μ A l) (Q : Set Point) : Records μ (A ∩ Q) (Events.select Q l) := by
  classical
  refine ⟨List.Pairwise.filter _ h.ordered,?_,?_,?_⟩
  · intro p
    simp only [Events.select,List.mem_filter,decide_eq_true_eq,h.mem,mem_inter_iff]
    tauto
  · exact fun p hp => h.unit p (List.mem_filter.mp hp).1
  · filter_upwards [h.support] with p hp hm using hp hm.1

theorem sum_meas [AddCommMonoid E] [MeasurableAdd₂ E] (hL : Measurable L)
    {g : Ω × Point → E} (hg : Measurable g) :
    Measurable (fun ω => ((L ω).map (fun p => g (ω,p))).sum) := by
  apply apply_meas (f := fun ω l => (l.map (fun p => g (ω,p))).sum) hL
  intro n
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_def]
  fun_prop

end Unified.Theory14.Events
