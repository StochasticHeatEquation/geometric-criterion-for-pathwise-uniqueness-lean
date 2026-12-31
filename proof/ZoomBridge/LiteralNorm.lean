import ZoomBridge.Uniform
import ZoomBridge.AllGate

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology NNReal ENNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.ZoomBridge.Literal
universe v

/-- The first supremum omits zero. In the second only the diagonal is removed. -/
abbrev Distinct := {p : FM × FM // p.1 ≠ p.2}
def weighted (f : FM → ℝ) := ⨆ x : State, |f x.val| / V x
def quotient (f : FM → ℝ) (p : Distinct) :=
  |f p.val.1 - f p.val.2| / charge p.val.1 p.val.2
def seminorm (f : FM → ℝ) := ⨆ p : Distinct, quotient f p
def combined (f : FM → ℝ) := weighted f + seminorm f
def cut (f : FM → ℝ) (x : State) := f x.val

/-- Both real suprema are only used on bounded sets of quotients. -/
def Test (f : FM → ℝ) : Prop :=
  Measurable f ∧ f 0 = 0 ∧ BddAbove (range fun x : State => |f x.val| / V x) ∧
    BddAbove (range (quotient f))

variable {f : FM → ℝ} {A N S : ℝ} {α γ b : ℝ} {K : Law}

theorem restored (h : f 0 = 0) : restoreZero 0 (cut f) = f := by
  funext μ
  by_cases z : μ = 0
  · simp [z,h]
  exact restoreZero_val (cut f) ⟨μ,z⟩

theorem charge_positive (p : Distinct) : 0 < charge p.val.1 p.val.2 :=
  mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le (load_one _ _)) _)
    (Real.rpow_pos_of_pos (gap_pos p.property) _)

theorem size_estimate (dom : ∀ x, |cut f x| ≤ N * V x) :
    ∀ x : State, |f x.val| / V x ≤ N :=
  fun x => (div_le_iff₀ (weight_pos yp zn (1/4) 8 x)).mpr (dom x)

theorem difference_estimate (hz : f 0 = 0) (h : Osc (modulus Y cost (1/8)) (cut f) S) :
    ∀ p : Distinct, quotient f p ≤ S := by
  intro p
  have v := restore_osc h p.val.1 p.val.2
  rw [restored hz,mul_assoc] at v
  exact (div_le_iff₀ (charge_positive p)).mpr v

theorem sharp (h : Test f) :
    0 ≤ weighted f ∧ 0 ≤ seminorm f ∧ (∀ x, |cut f x| ≤ weighted f * V x) ∧
    Osc (modulus Y cost (1/8)) (cut f) (seminorm f) := by
  obtain ⟨mf,hz,hv,hs⟩ := h
  have pv : ∀ x, 0 < V x := weight_pos yp zn (1/4) 8
  obtain ⟨x⟩ := inhabited_state
  let p : Distinct := ⟨(x.val,0),x.property⟩
  have hn : 0 ≤ weighted f :=
    (div_nonneg (abs_nonneg _) (pv x).le).trans (le_ciSup hv x)
  have hp : 0 ≤ seminorm f :=
    (div_nonneg (abs_nonneg _) (charge_positive p).le).trans (le_ciSup hs p)
  refine ⟨hn,hp,fun y => (div_le_iff₀ (pv y)).mp (le_ciSup hv y),?_⟩
  have val (a : Option State) : extZero (cut f) a = f (state a) := by
    cases a <;> simp [state,cut,extZero,hz]
  have yv (a : Option State) : extZero Y a = Unified.Local17.Physical.moment (state a) 128 := by
    cases a <;> simp [state,extZero,Y,Unified.Local17.Physical.moment_zero]
  intro a z
  rw [val,val,modulus,yv,yv]
  change |f (state a) - f (state z)| ≤ seminorm f * charge (state a) (state z)
  by_cases eq : state a = state z
  · rw [eq,sub_self,abs_zero]
    exact mul_nonneg hp (mul_nonneg
      (Real.rpow_nonneg (zero_le_one.trans (load_one _ _)) _)
      (Real.rpow_nonneg (tail_nonneg _ _) _))
  let q : Distinct := ⟨(state a,state z),eq⟩
  exact (div_le_iff₀ (charge_positive q)).mp (le_ciSup hs q)

theorem exact_bound (h : Test f) : CombinedBound V (modulus Y cost (1/8)) (cut f) (combined f) :=
  ⟨weighted f,seminorm f,(sharp h).1,(sharp h).2.1,le_rfl,(sharp h).2.2⟩

theorem from_bound (m : Measurable f) (z : f 0 = 0)
    (bd : CombinedBound V (modulus Y cost (1/8)) (cut f) A) : Test f ∧ combined f ≤ A := by
  obtain ⟨N,S,_,_,u,dom,osc⟩ := bd
  have w := size_estimate (f := f) dom
  have t := difference_estimate z osc
  let _ : Nonempty State := inhabited_state
  obtain ⟨x⟩ := inhabited_state
  let _ : Nonempty Distinct := ⟨⟨(x.val,0),x.property⟩⟩
  refine ⟨⟨m,z,⟨N,?_⟩,⟨S,?_⟩⟩, (add_le_add (ciSup_le w) (ciSup_le t)).trans u⟩
  · rintro _ ⟨y,rfl⟩
    exact w y
  · rintro _ ⟨p,rfl⟩
    exact t p

theorem full_cut (a : actualLaw.{v} K α γ) (hb : b ∈ Ioc (0:ℝ) 1) (h : Test f) :
    act (full K (powerIndex α γ) b) f =
      restoreZero 0 (act (transition K (powerIndex α γ) b) (cut f)) := by
  have heat := ((actual_states a).1 0).heat b hb
  have mc : Measurable (cut f) := h.1.comp measurable_subtypeVal
  have e := full_restored hb.1 heat mc (powerIndex α γ)
  rw [restored h.2.1] at e
  exact e

theorem cut_action (a : actualLaw.{v} K α γ) (hb : b ∈ Ioc (0:ℝ) 1) (h : Test f) :
    cut (act (full K (powerIndex α γ) b) f) =
      act (transition K (powerIndex α γ) b) (cut f) := by
  rw [full_cut a hb h]
  exact funext (restoreZero_val _)

/-- The same D works for all b ≤ s ≤ 1, including s = 1 and the zero input. -/
theorem uniform_combined (a : actualLaw.{0} K α γ) (hb : b ∈ Ioo (0:ℝ) 1) :
    let k := powerIndex α γ
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s ∈ Icc b 1, ∀ f : FM → ℝ, Test f →
      (∀ μ, Integrable f (full K k s μ)) ∧ Test (act (full K k s) f) ∧
      combined (act (full K k s) f) ≤ D * combined f := by
  obtain ⟨D,hd,u⟩ := Group12.Slice.uniform_short a hb
  refine ⟨D,hd,?_⟩
  intro s hs f h
  have bi : s ∈ Ioc (0:ℝ) 1 := ⟨hb.1.trans_le hs.1,hs.2⟩
  obtain ⟨hn,hp,dom,_⟩ := sharp h
  have mc : Measurable (cut f) := h.1.comp measurable_subtypeVal
  obtain ⟨_,m,bd⟩ := u s hs (combined f) (add_nonneg hn hp) (cut f) mc (exact_bound h)
  refine ⟨?_,from_bound ?_ ?_ ?_⟩
  · intro μ
    have heat := ((actual_states a).1 μ).heat s bi
    refine ((wide_integrable bi.1 μ heat (powerIndex α γ)).const_mul (weighted f)).mono'
      h.1.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    have q := restore_size dom y
    rw [restored h.2.1] at q
    rw [Real.norm_eq_abs]
    exact q
  · rw [full_cut a bi h]
    exact restore_meas m
  · rw [full_cut a bi h,restoreZero_zero]
  · rw [cut_action a bi h]
    exact bd

theorem exact_smoothing (a : actualLaw.{v} K α γ) (hb : b ∈ Ioo (0:ℝ) 1)
    (surv : localSurvival K (powerIndex α γ) b) :
    let k := powerIndex α γ
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ f : FM → ℝ, Test f →
      seminorm (act (full K k b) f) ≤ ε * seminorm f + C * weighted f := by
  intro k ε he
  obtain ⟨C,hC,cmp⟩ := smoothing_all a hb surv ε he
  refine ⟨C,hC,?_⟩
  intro f h
  have bi : b ∈ Ioc (0:ℝ) 1 := ⟨hb.1,hb.2.le⟩
  obtain ⟨hn,hp,dom,osc⟩ := sharp h
  have mc : Measurable (cut f) := h.1.comp measurable_subtypeVal
  have out := cmp (cut f) (weighted f) (seminorm f) mc hn hp dom osc
  rw [← cut_action a bi h] at out
  have z : act (full K (powerIndex α γ) b) f 0 = 0 := by rw [full_cut a bi h,restoreZero_zero]
  obtain ⟨x⟩ := inhabited_state
  let _ : Nonempty Distinct := ⟨⟨(x.val,0),x.property⟩⟩
  exact ciSup_le (difference_estimate z out)

end SHEUnified.ZoomBridge.Literal
end
#print SHEUnified.ZoomBridge.Literal.Test
#print SHEUnified.ZoomBridge.Literal.weighted
#print SHEUnified.ZoomBridge.Literal.seminorm
#print SHEUnified.ZoomBridge.Literal.quotient
#print Unified.Local17.Physical.charge
#check @SHEUnified.ZoomBridge.Literal.sharp
#print axioms SHEUnified.ZoomBridge.Literal.sharp
#check @SHEUnified.ZoomBridge.Literal.from_bound
#print axioms SHEUnified.ZoomBridge.Literal.from_bound
#check @SHEUnified.ZoomBridge.Literal.uniform_combined
#print axioms SHEUnified.ZoomBridge.Literal.uniform_combined
#check @SHEUnified.ZoomBridge.Literal.exact_smoothing
#print axioms SHEUnified.ZoomBridge.Literal.exact_smoothing
