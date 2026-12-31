import G19Kernels
import Unified.Local16.CausalVersion14
import DotRestricted

open MeasureTheory Set Filter SheTheorem Unified.Tail
open scoped NNReal ENNReal Topology InnerProductSpace

noncomputable section
namespace SHEUnified.Group19.Killed
open DotIntegrals.Future

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {t T : ℝ≥0} {C : Set Ω} {Θ : Ω → Ω}
    {E : Type*} [NormedAddCommGroup E]

abbrev Integrand (Ω : Type*) (E : Type*) := ℝ≥0 → Ω → ℝ → E
abbrev Graph (Ω : Type*) (E : Type*) := Integrand Ω E → (ℝ≥0 → Ω → E) → Prop

def onPlane (A : Integrand Ω E) (w : Ω) (q : Plane) := A q.1.toNNReal w q.2
def asField (f : Ω → Plane → E) : Integrand Ω E := fun s w y => f w (s,y)

theorem onPlane_asField (f : Ω → Plane → E) :
    equalOn P t T f (onPlane (asField f)) := by
  filter_upwards with w
  filter_upwards [strip_mem t T] with q hq
  have h : 0 ≤ q.1 := (NNReal.coe_nonneg t).trans
    (Real.lt_toNNReal_iff_coe_lt.mp hq.1).le
  simp [onPlane,asField,Real.coe_toNNReal _ h]

/-- A value is witnessed by an actual native integral of some representative
of the given equivalence class on the strip. -/
def HasValue (P : Measure Ω) (t T : ℝ≥0) (J : Graph Ω E)
    (f : Ω → Plane → E) (X : Ω → E) : Prop :=
  ∃ A M, equalOn P t T f (onPlane A) ∧ J A M ∧ X = M T

def pickValue (Q : (Ω → E) → Prop) : Ω → E := by
  classical
  exact if h : ∃ X, Q X then h.choose else 0

def operatorAt (P : Measure Ω) (t T : ℝ≥0) (J : Graph Ω E) : Integral Ω E :=
  fun f => pickValue (HasValue P t T J f)

theorem hasValue_transfer {J : Graph Ω E} {X : Ω → E} {f g : Ω → Plane → E}
    (h : equalOn P t T f g) (hx : HasValue P t T J f X) :
    HasValue P t T J g X := by
  obtain ⟨A,M,e,hj,rfl⟩ := hx
  refine ⟨A,M,?_,hj,rfl⟩
  filter_upwards [h,e] with w hw ew
  exact hw.symm.trans ew

theorem operator_respects (P : Measure Ω) (t T : ℝ≥0) (J : Graph Ω E) :
    Respects P t T (operatorAt P t T J) := by
  intro f g h
  have h' : equalOn P t T g f := h.mono fun _ a => a.symm
  have he : HasValue P t T J f = HasValue P t T J g :=
    funext fun _ => propext ⟨hasValue_transfer h,hasValue_transfer h'⟩
  exact EventuallyEq.of_eq (congrArg pickValue he)

def Determined (P : Measure Ω) (t T : ℝ≥0) (J : Graph Ω E) : Prop :=
  ∀ A B M N, equalOn P t T (onPlane A) (onPlane B) →
    J A M → J B N → M T =ᵐ[P] N T

theorem evaluate {J : Graph Ω E} (hc : Determined P t T J)
    {f : Ω → Plane → E} {A : Integrand Ω E} {M : ℝ≥0 → Ω → E}
    (he : equalOn P t T f (onPlane A)) (hj : J A M) :
    operatorAt P t T J f =ᵐ[P] M T := by
  classical
  have hv : ∃ X, HasValue P t T J f X := ⟨M T,A,M,he,hj,rfl⟩
  have hx : HasValue P t T J f (operatorAt P t T J f) := by
    rw [operatorAt,pickValue,dif_pos hv]
    exact hv.choose_spec
  obtain ⟨B,N,e,k,eq⟩ := hx
  rw [eq]
  refine hc _ _ _ _ ?_ k hj
  filter_upwards [he,e] with w hw ew
  exact ew.symm.trans hw

variable [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem unmask (A : Integrand Ω E) : mask univ A = A := by
  funext s w y
  simp [mask]

theorem asField_pred {f : Ω → Plane → E} (h : predInput F f) :
    Pred F (asField f) := by
  letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  unfold predInput at h
  exact h.measurable

theorem asField_clock {f : Ω → Plane → E} {α : ℝ} (ha : 0 < α) (h : predInput F f)
    (hf : ∀ᵐ w ∂P, MemLp (f w) (ENNReal.ofReal α) (strip t T)) :
    ∀ᵐ w ∂P, clock α t T (asField f) w ≠ ∞ := by
  filter_upwards [hf,onPlane_asField (P:=P) (t:=t) (T:=T) f] with w hw he
  have hm : Measurable (onPlane (asField f) w) :=
    (asField_pred h).meas.comp measurable_prodMk_left
  have hl : MemLp (onPlane (asField f) w) (ENNReal.ofReal α) (strip t T) :=
    MemLp.ae_eq he hw
  have hL := (memLp_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top hl.aestronglyMeasurable).mp hl
  rw [ENNReal.toReal_ofReal ha.le,strip,lintegral_prod _ (hm.eNorm.pow_const _).aemeasurable] at hL
  exact hL.ne

theorem allWindow {A B : Integrand Ω E} (p : Pred F A) (q : Pred F B)
    (h : equalOn P t T (onPlane A) (onPlane B)) :
    ∀ᵐ z : Ω × Plane ∂P.prod volume,
      window t T A z.2.1.toNNReal z.1 z.2.2 = window t T B z.2.1.toNNReal z.1 z.2.2 := by
  have wp : Pred F (window t T A) := by
    simpa only [unmask] using p.mask_window (show MeasurableSet[F t] (univ : Set Ω) from .univ) T
  have wq : Pred F (window t T B) := by
    simpa only [unmask] using q.mask_window (show MeasurableSet[F t] (univ : Set Ω) from .univ) T
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun wp.meas wq.meas)).mpr
  filter_upwards [h] with w hw
  rw [strip_eq] at hw
  filter_upwards [(ae_restrict_iff' (measurableSet_Ioc.preimage measurable_fst)).mp hw] with z hz
  change window t T A z.1.toNNReal w z.2 = window t T B z.1.toNNReal w z.2
  by_cases a : z.1.toNNReal ∈ Ioc t T
  · rw [window,window,if_pos a,if_pos a]
    exact hz ⟨Real.lt_toNNReal_iff_coe_lt.mp a.1,Real.toNNReal_le_iff_le_coe.mp a.2⟩
  · simp [window,a]

theorem pulled_rep (f : Ω → Plane → E) :
    equalOn P t T (pull C Θ f) (onPlane (pulled t T C Θ (asField f))) := by
  filter_upwards with w
  filter_upwards [strip_mem t T] with q hq
  have h : 0 ≤ q.1 := (NNReal.coe_nonneg t).trans
    (Real.lt_toNNReal_iff_coe_lt.mp hq.1).le
  by_cases hc : w ∈ C
  · rw [pull,indicator_of_mem hc,onPlane,pulled_in _ hc hq]
    simp [asField,Real.coe_toNNReal _ h]
  · rw [pull,indicator_of_notMem hc,onPlane,pulled_out _ hc]
    rfl

theorem rule_from_graph {J : Graph Ω E} {α : ℝ} (ha : 0 < α)
    (R : Restriction P F t T C Θ) (hc : Determined P t T J)
    (h : ∀ A : Integrand Ω E, Pred F A → (∀ᵐ w ∂P, clock α t T A w ≠ ∞) →
      ∃ M L, J A M ∧ J (pulled t T C Θ A) L ∧
        ∀ᵐ w ∂P, L T w = C.indicator (M T ∘ Θ) w) :
    RestrictedRule P F C Θ t T α (operatorAt P t T J) := by
  intro f pf lf
  obtain ⟨M,L,hM,hL,he⟩ := h _ (asField_pred pf) (asField_clock ha pf lf)
  have hm := evaluate hc (onPlane_asField f) hM
  have hl := evaluate hc (pulled_rep (C:=C) (Θ:=Θ) f) hL
  filter_upwards [R.pull_ae hm,hl,he] with w hw h1 h2
  rw [h1,h2]
  by_cases a : w ∈ C
  · simpa only [indicator_of_mem a,Function.comp_apply] using (hw a).symm
  · simp [a]

theorem transport (R : Restriction P F t T C Θ) : Transport P C Θ := by
  obtain ⟨K,hK,d⟩ := R.dom
  exact ⟨R.meas.aemeasurable,K.toNNReal,by rwa [ENNReal.coe_toNNReal hK]⟩

theorem restrict_id (P : Measure Ω) (hc : MeasurableSet[F t] C) :
    Restriction P F t T C id := by
  refine ⟨hc,measurable_id,⟨1,by simp,?_⟩,fun s hs _ A hA => (F.mono hs _ hc).inter hA⟩
  simpa using (Measure.restrict_le_self (μ := P) (s := C))

end SHEUnified.Group19.Killed
end
