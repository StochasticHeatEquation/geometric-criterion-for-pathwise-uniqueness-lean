import JointTransport.Gap
import Unified.Local17.KernelProjection
import Unified.Local17.OrderedWeakKernel
import Unified.Local17.PhysicalBridge
import Unified.ResolveSemigroup

/- The pair is not ordered. orderedKernel and orderedAlpha are the existing
two-branch notation for the very same state kernel, with no change of law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology ProbabilityTheory
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical

universe v

def sameDriver (i : Option Stable.Index) (γ : ℝ)
    {Ω : Type v} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) [F.IsRightContinuous] [F.IsComplete P]
    (μ ν : FM) (X U : Paths.Process Ω) (u v : Paths.Field Ω) : Prop :=
  match i with
  | none => ∃ W : WhiteNoise P F, Gaussian.Solution W γ μ X u ∧ Gaussian.Solution W γ ν U v
  | some a => ∃ D : Stable.MarkedPRM a P F,
      Stable.LocalSolution D γ μ X u ∧ Stable.LocalSolution D γ ν U v

def inBox (L : ℝ) (μ : FM) : Prop := L⁻¹ ≤ moment μ 1 ∧ moment μ 128 ≤ L

structure Pair (i : Option Stable.Index) (γ L : ℝ) where
  Ω : Type v
  [m : MeasurableSpace Ω]
  P : Measure Ω
  [pr : IsProbabilityMeasure P]
  F : Filtration ℝ≥0 m
  [rc : F.IsRightContinuous]
  [ic : F.IsComplete P]
  μ : FM
  ν : FM
  left : inBox L μ
  right : inBox L ν
  X : Paths.Process Ω
  U : Paths.Process Ω
  u : Paths.Field Ω
  v : Paths.Field Ω
  common : sameDriver i γ P F μ ν X U u v

structure Spectral (K : Law) (k ρ : ℝ) (Φ : FM → ℝ) : Prop where
  rho : ρ ∈ Ioo (0:ℝ) (1/2)
  meas : Measurable Φ
  weight : ∀ μ, 0 ≤ Φ μ ∧ Φ μ ≤ wide μ
  box : positiveBoxes Φ
  eigen : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus k b Φ μ = b ^ ρ * Φ μ

variable {K : Law} {k ρ L s t α γ : ℝ} {i : Option Stable.Index} {Φ : FM → ℝ}
    {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ ν : FM} {X U : Paths.Process Ω} {u v₀ : Paths.Field Ω}

def marginal (K : Law) (P : Measure Ω) (F : Filtration ℝ≥0 m) (α : ℝ) (μ : FM)
    (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop :=
  Paths.PathData P F α μ X u ∧ (∀ t, P.map (X t) = K t μ) ∧
    ∀ t, Shift.Transition P F X t (K t)

theorem marginals [F.IsRightContinuous] [F.IsComplete P]
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (h : sameDriver i γ P F μ ν X U u v₀) :
    marginal (orderedKernel.{v} i hg) P F (orderedAlpha i) μ X u ∧
    marginal (orderedKernel.{v} i hg) P F (orderedAlpha i) ν U v₀ := by
  cases i with
  | none =>
    obtain ⟨W,hx,hy⟩ := h
    exact ⟨⟨hx.paths,Shift.white_from_state (Shift.white_start_iff.mp hx).2,
        Shift.white_transition hx⟩,
      ⟨hy.paths,Shift.white_from_state (Shift.white_start_iff.mp hy).2,
        Shift.white_transition hy⟩⟩
  | some a =>
    obtain ⟨D,hx,hy⟩ := h
    exact ⟨⟨hx.paths,Shift.jump_from_state (Shift.jump_start_iff.mp hx).2,
        Shift.jump_transition hx⟩,
      ⟨hy.paths,Shift.jump_from_state (Shift.jump_start_iff.mp hy).2,
        Shift.jump_transition hy⟩⟩

theorem box_upper (e : Spectral K k ρ Φ) (h : inBox L μ) : Φ μ ≤ L ^ (1/4:ℝ) := by
  have hn (d : ℝ) : 0 ≤ moment μ d := integral_nonneg fun x => heatKernel_nonneg d x
  apply (e.weight μ).2.trans
  unfold wide
  exact (mul_le_of_le_one_right (Real.rpow_nonneg (hn _) _)
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hn 1]) (by norm_num))).trans
      (Real.rpow_le_rpow (hn _) h.2 (by norm_num))

def value (Φ : FM → ℝ) (k : ℝ) (X : Paths.Process Ω) (s : ℝ) (w : Ω) :=
  Φ (focus (1-s) k 0 (X s.toNNReal w))

def mart (Φ : FM → ℝ) (k ρ : ℝ) (X : Paths.Process Ω) (s : ℝ) (w : Ω) :=
  (1-s) ^ (-ρ) * value Φ k X s w

theorem zoom_mean (e : Spectral K k ρ Φ) (h : marginal K P F α μ X u)
    (ht : t ∈ Ioo (0:ℝ) 1) (hp : 0 < Φ μ) :
    Integrable (mart Φ k ρ X t) P ∧ (∫ w, mart Φ k ρ X t w ∂P) = Φ μ := by
  let f := Φ ∘ focus (1-t) k 0
  have mf : Measurable f := e.meas.comp (focus_meas _ _ _)
  have pt := sub_pos.mpr ht.2
  have mX : Measurable (X t.toNNReal) := h.1.adapted.measurable
  have eq : (∫ w, mart Φ k ρ X t w ∂P) = Φ μ := by
    unfold mart
    rw [integral_const_mul]
    change (1-t)^(-ρ) * (∫ w, f (X t.toNNReal w) ∂P) = _
    rw [← integral_map mX.aemeasurable mf.aestronglyMeasurable,h.2.1]
    have eig := e.eigen (1-t) ⟨pt,sub_le_self _ ht.1.le⟩ μ
    unfold readQ at eig
    rw [sub_sub_cancel] at eig
    change (∫ ν, f ν ∂K t.toNNReal μ) = _ at eig
    rw [eig,Real.rpow_neg pt.le,inv_mul_cancel_left₀ (Real.rpow_pos_of_pos pt ρ).ne']
  refine ⟨?_,eq⟩
  by_contra bad
  exact hp.ne' (eq.symm.trans (integral_undef bad))

theorem zoom_step (e : Spectral K k ρ Φ) (z : scaling K k)
    (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) t) (ν : FM) :
    (∫ η, (1-t)^(-ρ) * Φ (focus (1-t) k 0 η) ∂K (t-s).toNNReal ν) =
      (1-s)^(-ρ) * Φ (focus (1-s) k 0 ν) := by
  have ps : 0 < 1-s := by linarith [hs.2,ht.2]
  have pt := sub_pos.mpr ht.2
  let b := (1-t)/(1-s)
  have bp : 0 < b := div_pos pt ps
  have bl : b ≤ 1 := (div_le_one ps).mpr (by linarith [hs.2])
  have step := z (1-s) (t-s) 0 ps (sub_nonneg.mpr hs.2) (by linarith [ht.2]) ν
  rw [show (t-s)/(1-s) = 1-b by unfold b; field_simp; ring] at step
  have eig := e.eigen b ⟨bp,bl⟩ (focus (1-s) k 0 ν)
  unfold readQ at eig
  erw [← step,integral_map (focus_meas (1-s) k 0).aemeasurable
    (e.meas.comp (focus_meas b k 0)).aestronglyMeasurable] at eig
  have hmul : (1-s)*b = 1-t := by unfold b; field_simp
  simp only [Function.comp_apply,focus_mul bp ps,hmul] at eig
  rw [integral_const_mul,eig,Real.rpow_neg pt.le,Real.rpow_neg ps.le]
  unfold b
  rw [Real.div_rpow pt.le ps.le]
  have h₁ := Real.rpow_pos_of_pos pt ρ
  have h₂ := Real.rpow_pos_of_pos ps ρ
  field_simp

theorem zoom_conditional (e : Spectral K k ρ Φ) (z : scaling K k)
    (h : marginal K P F α μ X u) (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) t)
    (hi : Integrable (mart Φ k ρ X t) P) :
    P[mart Φ k ρ X t | F s.toNNReal] =ᵐ[P] mart Φ k ρ X s := by
  let f := fun ν => (1-t)^(-ρ) * Φ (focus (1-t) k 0 ν)
  have mf : Measurable f := measurable_const.mul (e.meas.comp (focus_meas _ _ _))
  have eq : s.toNNReal + (t-s).toNNReal = t.toNNReal := by
    rw [← Real.toNNReal_add hs.1 (sub_nonneg.mpr hs.2)]
    congr 1
    ring
  have im : Integrable (fun w => f (X (s.toNNReal + (t-s).toNNReal) w)) P := by
    rw [eq]
    exact hi
  have he := Bands.kernelProjection h.1.adapted (h.2.2 (t-s).toNNReal) mf im
  rw [eq] at he
  exact he.trans (ae_of_all _ fun w => zoom_step e z ht hs (X s.toNNReal w))

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.marginals
#print axioms Unified.JointTransport.Rigidity.marginals
#check @Unified.JointTransport.Rigidity.box_upper
#print axioms Unified.JointTransport.Rigidity.box_upper
#check @Unified.JointTransport.Rigidity.zoom_mean
#print axioms Unified.JointTransport.Rigidity.zoom_mean
#check @Unified.JointTransport.Rigidity.zoom_step
#print axioms Unified.JointTransport.Rigidity.zoom_step
#check @Unified.JointTransport.Rigidity.zoom_conditional
#print axioms Unified.JointTransport.Rigidity.zoom_conditional
