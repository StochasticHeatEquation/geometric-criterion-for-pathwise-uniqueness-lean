import Unified.Theory14.Tagged

open MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Dual

variable {M Ω : Type} [MeasurableSpace M] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [StandardBorelSpace Ω] {η : Measure M}
    {A : Ω → Set M} {d : ℕ} {v : ℝ}

theorem terminal_covariance (E : Grid M η) (S : Scheme d M) (f : State d) (hv : 0 < v)
    (clock : M → ℝ) (F : ℝ → ℝ → State d →o State d)
    {Z : Ω → E.Code} (hz : Measurable Z)
    (hi : ∀ t, iIndepFun (fun j ω => (Z ω).val t j) P)
    (law : ∀ t j, P.map (fun ω => (Z ω).val t j) = poissonMeasure (η (E.cell t j)).toNNReal)
    {Y : Ω → State d} (hy : Measurable Y)
    (path : ∀ᵐ ω ∂P, E.Terminal S f v clock F (Z ω) (Y ω))
    {l : ℝ} (hl : 0 < l) (x y : State d) :
    0 ≤ covariance (fun ω => test l x (Y ω)) (fun ω => test l y (Y ω)) P := by
  classical
  have : MeasurableEq (E.Code × State d) := by
    let f (p : E.Code × State d) := (p.1.val,p.2)
    have mf : Measurable f := (measurable_subtypeVal.comp measurable_fst).prodMk measurable_snd
    have inj : Function.Injective f := fun _ _ eq =>
      Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (by have h := congrArg Prod.snd eq; exact h)
    constructor
    have diag : diagonal (E.Code × State d) = {p | f p.1 = f p.2} :=
      Set.ext fun _ => inj.eq_iff.symm
    rw [diag]
    exact measurableSet_eq_fun (mf.comp measurable_fst) (mf.comp measurable_snd)
  have joint : ∀ᵐ p ∂P.map (fun ω => (Z ω,Y ω)), E.Terminal S f v clock F p.1 p.2 :=
    ae_image (hz.prodMk hy) path
  obtain ⟨V,G,mv,mg,ok,hterm⟩ := terminal_section hz hy _
    (E.terminal_unique S f v clock F hv) joint
  let pts (z : E.Code) := if h : z ∈ G then (hterm z h).choose else ∅
  have good (z : E.Code) (h : z ∈ G) :
      (∀ t j, (pts z ∩ E.cell t j).Finite) ∧
      (∀ t j, 0 < z.val t j ↔ ∃ a ∈ pts z, a ∈ E.cell t j) ∧
      InjOn clock (pts z) ∧
      ∃ p : Path S f v clock F (pts z), V z = p.state v := by
    rw [show pts z = (hterm z h).choose by simp [pts,h]]
    exact (hterm z h).choose_spec
  have hc (t : ℕ) (j : Fin (E.dim t)) : Measurable fun ω => (Z ω).val t j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply t).comp (measurable_subtypeVal.comp hz))
  have h := poisson_chain_covariance E Z hc hi law S f hv clock F pts V mv mg
    (ok.mono fun _ h => h.1) (fun z h => (good z h).1) (fun z h => (good z h).2.1)
    (fun z h => (good z h).2.2.1) (fun z h => (good z h).2.2.2) hl x y
  have hmean (u : State d) : (∫ ω, test l u (Y ω) ∂P) = ∫ ω, test l u (V (Z ω)) ∂P :=
    integral_congr_ae (ok.mono fun _ ho => congrArg (test l u) ho.2)
  unfold covariance at h ⊢
  rw [hmean x, hmean y]
  refine h.trans_eq (integral_congr_ae ?_)
  filter_upwards [ok] with ω ho
  rw [ho.2]

theorem Input.path_covariance [SigmaFinite η] [CountablyGenerated M] [SeparatesPoints M]
    [MeasurableSingletonClass M] (I : Input P η A)
    (S : Scheme d M) (f : State d) (hv : 0 < v)
    (clock : M → ℝ) (F : ℝ → ℝ → State d →o State d)
    {Y : Ω → State d} (hy : Measurable Y)
    (simple : ∀ᵐ ω ∂P, InjOn clock (A ω))
    (paths : ∀ᵐ ω ∂P, ∃ p : Path S f v clock F (A ω), Y ω = p.state v)
    {l : ℝ} (hl : 0 < l) (x y : State d) :
    0 ≤ covariance (fun ω => test l x (Y ω)) (fun ω => test l y (Y ω)) P := by
  obtain ⟨B,mb,hb,⟨E⟩⟩ := Exhaust.exists_grid η
  obtain ⟨Z,hz,rep,hi,law⟩ := I.code mb E
  refine terminal_covariance E (S.restrict B) f hv (fun p => clock p.val)
    F hz hi law hy ?_ hl x y
  filter_upwards [rep,simple,paths,I.avoid mb.compl (ae_iff.mp hb)] with ω hr ht hp ha
  obtain ⟨p,hp⟩ := hp
  have sub : A ω ⊆ B := by simpa using ha
  exact ⟨Subtype.val ⁻¹' A ω,fun t j => (image_support (hr t j)).1,
    fun t j => (image_support (hr t j)).2,fun _ hx _ hy eq => Subtype.ext (ht hx hy eq),
    p.restrict sub,hp⟩

end Unified.Theory14.Dual
