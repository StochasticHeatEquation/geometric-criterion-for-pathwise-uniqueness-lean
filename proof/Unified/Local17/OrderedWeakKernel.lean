import Unified.Local17.OrderedWeakKernelMap
import Unified.Local17.WeakHeat
import Unified.Local17.KernelScale
import Unified.Local17.SurvivalSmoothing

/-! Ordered weak realizations at arbitrary finite starts. The occupation
estimate is on the original space and is not used for the ordered law.
The index none denotes white noise, some a the marked stable noise. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local17.Physical

universe v

def orderedAlpha : Option Stable.Index → ℝ
  | none => 2
  | some a => a.val

variable {i : Option Stable.Index} {γ : ℝ}

def orderedKernel (i : Option Stable.Index) {γ : ℝ}
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) : Law :=
  match i with
  | none => Shift.whiteKernel.{v} hg
  | some a => Shift.jumpKernel.{v} (b := a) hg

theorem ordered_actual (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) :
    actualLaw.{v} (orderedKernel.{v} i hg) (orderedAlpha i) γ := by
  cases i with
  | none => exact white_actual_law.{v} hg
  | some a => exact jump_actual_law.{v} (a := a) hg

def orderedWeak (i : Option Stable.Index) (γ : ℝ)
    {Ω : Type v} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) [F.IsRightContinuous] [F.IsComplete P]
    (μ : FM) (X : Paths.Process Ω) : Prop :=
  match i with
  | none => ∃ (W : WhiteNoise P F) (u : Paths.Field Ω), Gaussian.WeakSolution W γ μ X u
  | some a => ∃ (D : Stable.MarkedPRM a P F) (u : Paths.Field Ω),
      Stable.LocalWeakSolution D γ μ X u

theorem ordered_weak_law (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} (ne : μ ≠ 0) (h : orderedWeak i γ P F μ X) :
    ∀ t, Measurable (X t) ∧ P.map (X t) = orderedKernel.{v} i hg t μ := by
  intro t
  cases i with
  | none =>
    obtain ⟨W,u,sol⟩ := h
    have l := white_weak_heat ne sol
    exact ⟨l.1.adapted.measurable,l.2.1 t⟩
  | some a =>
    obtain ⟨D,u,sol⟩ := h
    have l := jump_weak_heat ne sol
    exact ⟨l.1.adapted.measurable,l.2.1 t⟩

/-- The two drivers in orderedWeak need not be identical. The process
Z is the nonnegative difference, denoted V in the coupling lemma. -/
structure OrderedWeakPair (i : Option Stable.Index) (γ : ℝ) (ν δ : FM) where
  Ω : Type v
  [m : MeasurableSpace Ω]
  P : Measure Ω
  [pr : IsProbabilityMeasure P]
  F : Filtration ℝ≥0 m
  [rc : F.IsRightContinuous]
  [ic : F.IsComplete P]
  X : Paths.Process Ω
  U : Paths.Process Ω
  Z : Paths.Process Ω
  upper : orderedWeak i γ P F (ν + δ) X
  lower : (ν ≠ 0 ∧ orderedWeak i γ P F ν U) ∨ (ν = 0 ∧ U = 0)
  adapted : Adapted F Z
  split : ∀ᵐ ω ∂P, ∀ t, X t ω = U t ω + Z t ω

def originalWindow {ν δ : FM} (w : OrderedWeakPair.{v} i γ ν δ) (t : ℝ≥0) (L : ℝ) : ℝ :=
  letI := w.m
  w.P.real {ω | 0 < (w.Z t ω : Measure ℝ) (Icc (-L) L)}

abbrev OrderedWeakFamily (i : Option Stable.Index) (γ : ℝ) :=
  ∀ ν δ : FM, δ ≠ 0 → OrderedWeakPair.{v} i γ ν δ

def originalSurvival (w : OrderedWeakFamily.{v} i γ) : Prop :=
  ∀ t ∈ Ioc (0:ℝ) 1, ∀ L : ℝ, 0 < L → ∃ C : ℝ, 0 ≤ C ∧
    ∀ ν δ : FM, ∀ h : δ ≠ 0, originalWindow (w ν δ h) t.toNNReal L ≤ C * moment δ 4

def orderedFullLaw (K : Law) (k s : ℝ) (μ ν : FM) (p : Measure (FM × FM)) : Prop :=
  IsProbabilityMeasure p ∧
  p.map Prod.fst = full K k s μ ∧ p.map Prod.snd = full K k s ν ∧
  ∀ᵐ z ∂p, (z.2 : Measure ℝ) ≤ (z.1 : Measure ℝ)

theorem ordered_push_joint {K : Law} {μ ν : FM}
    {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X U Z : Ω → FM} {s : ℝ} (hs : 0 < s) (k : ℝ)
    (hx : Measurable X ∧ P.map X = K (1-s).toNNReal μ)
    (hu : Measurable U ∧ P.map U = K (1-s).toNNReal ν)
    (eq : ∀ᵐ ω ∂P, X ω = U ω + Z ω) :
    ∃ p, orderedFullLaw K k s μ ν p ∧ ∀ R : ℝ, p.real (agree R)ᶜ =
      P.real {ω | 0 < (Z ω : Measure ℝ) (Icc (-(Real.sqrt s * R)) (Real.sqrt s * R))} := by
  let f := fun ω => (focus s k 0 (X ω),focus s k 0 (U ω))
  have mf : Measurable f := ((focus_meas s k 0).comp hx.1).prodMk
    ((focus_meas s k 0).comp hu.1)
  refine ⟨P.map f,⟨(Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance,
    ?_,?_,?_⟩,?_⟩
  · rw [Measure.map_map measurable_fst mf,full,Kernel.map_apply _ (focus_meas _ _ _),
      ← hx.2,Measure.map_map (focus_meas _ _ _) hx.1]
    rfl
  · rw [Measure.map_map measurable_snd mf,full,Kernel.map_apply _ (focus_meas _ _ _),
      ← hu.2,Measure.map_map (focus_meas _ _ _) hu.1]
    rfl
  · apply (ae_map_iff mf.aemeasurable ordered_measure_event).mpr
    exact eq.mono fun _ h => ordered_focus_difference h s k
  · intro R
    rw [map_measureReal_apply mf (agree_meas R).compl]
    apply measureReal_congr
    filter_upwards [eq] with ω h
    exact ordered_disagree_iff h hs k R


theorem ordered_pair_output (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (w : OrderedWeakFamily.{v} i γ) {μ ν : FM} (le : (ν : Measure ℝ) ≤ (μ : Measure ℝ))
    (ne : μ ≠ ν) {s : ℝ} (hs : 0 < s) (k : ℝ) :
    ∃ (hd : variation μ ν ≠ 0) (p : Measure (FM × FM)),
      orderedFullLaw (orderedKernel.{v} i hg) k s μ ν p ∧
      ∀ R : ℝ, p.real (agree R)ᶜ =
        originalWindow (w ν (variation μ ν) hd) (1-s).toNNReal (Real.sqrt s * R) := by
  have add : ν + variation μ ν = μ := by
    apply Subtype.ext
    rw [add_comm]
    exact variation_add_of_order le
  have hd : variation μ ν ≠ 0 := by
    intro h
    rw [h,add_zero] at add
    exact ne add.symm
  have hm : μ ≠ 0 := by
    intro h
    apply ne
    apply Subtype.ext
    exact le_antisymm (by rw [h]; exact fun _ => bot_le) le
  refine ⟨hd,?_⟩
  let pair := w ν (variation μ ν) hd
  let _ := pair.m
  let _ := pair.pr
  let _ := pair.rc
  let _ := pair.ic
  have upper := pair.upper
  rw [add] at upper
  let t := (1-s).toNNReal
  have hx := ordered_weak_law hg hm upper t
  have hu : Measurable (pair.U t) ∧ pair.P.map (pair.U t) = orderedKernel.{v} i hg t ν := by
    rcases pair.lower with ⟨nz,l⟩ | ⟨hz,hu⟩
    · exact ordered_weak_law hg nz l t
    · have hzero : orderedKernel.{v} i hg t ν = Measure.dirac 0 :=
        (congrArg (orderedKernel.{v} i hg t) hz).trans ((actual_states (ordered_actual.{v} hg)).2.2 t)
      rw [hu,hzero]
      change Measurable (fun _ : pair.Ω => (0:FM)) ∧ pair.P.map (fun _ => (0:FM)) = _
      exact ⟨measurable_const,by rw [Measure.map_const,measure_univ,one_smul]⟩
  exact ordered_push_joint (s := s) hs k hx hu (Z := pair.Z t) (pair.split.mono fun _ h => h t)

/-- No occupation estimate or common sample space is needed here. -/
theorem ordered_weak_kernel (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (w : OrderedWeakFamily.{v} i γ) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1)
    {μ ν : FM} (le : (ν : Measure ℝ) ≤ (μ : Measure ℝ)) :
    ∃ p, orderedFullLaw (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) s μ ν p := by
  let k := powerIndex (orderedAlpha i) γ
  by_cases e : μ = ν
  · subst ν
    let K := orderedKernel.{v} i hg
    let _ : ∀ t, IsMarkovKernel (K t) := atStart.markov (actual_states (ordered_actual.{v} hg)).1
    let P := K (1-s).toNNReal μ
    have hx : Measurable (id : FM → FM) ∧ P.map id = K (1-s).toNNReal μ :=
      ⟨measurable_id,Measure.map_id⟩
    obtain ⟨p,hp,_⟩ := ordered_push_joint (Z := fun _ => 0) hs.1 k hx hx
      (ae_of_all _ fun _ => (add_zero _).symm)
    exact ⟨p,hp⟩
  obtain ⟨_,p,hp,_⟩ := ordered_pair_output hg w le e hs.1 k
  exact ⟨p,hp⟩

theorem ordered_white_kernel (hg : 1/2 ≤ γ ∧ γ < 1) (w : OrderedWeakFamily.{v} none γ)
    {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) {μ ν : FM} (le : (ν : Measure ℝ) ≤ (μ : Measure ℝ)) :
    ∃ p, orderedFullLaw (Shift.whiteKernel.{v} hg) (powerIndex 2 γ) s μ ν p :=
  ordered_weak_kernel (i := none) hg w hs le

theorem ordered_jump_kernel {a : Stable.Index} (hg : 1/a.val ≤ γ ∧ γ < 1)
    (w : OrderedWeakFamily.{v} (some a) γ) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1)
    {μ ν : FM} (le : (ν : Measure ℝ) ≤ (μ : Measure ℝ)) :
    ∃ p, orderedFullLaw (Shift.jumpKernel.{v} (b := a) hg) (powerIndex a.val γ) s μ ν p :=
  ordered_weak_kernel (i := some a) hg w hs le

theorem ordered_local_survival (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (w : OrderedWeakFamily.{v} i γ) (occ : originalSurvival w)
    {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) :
    localSurvival (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) b := by
  intro R hr
  have ht : 1-b ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr hb.2,sub_le_self _ hb.1.le⟩
  obtain ⟨C,hc,bound⟩ := occ (1-b) ht (Real.sqrt b * R) (mul_pos (Real.sqrt_pos.mpr hb.1) hr)
  refine ⟨C * Real.sqrt 32,mul_nonneg hc (Real.sqrt_nonneg _),?_⟩
  intro μ ν le ne
  obtain ⟨hd,p,⟨pr,fst,snd,ord⟩,bad⟩ := ordered_pair_output hg w le ne hb.1
    (powerIndex (orderedAlpha i) γ)
  refine ⟨p,pr,fst,snd,ord,?_⟩
  rw [bad R,mul_assoc]
  exact (bound ν (variation μ ν) hd).trans
    (mul_le_mul_of_nonneg_left (ordered_four_moment _) hc)

/-- Both actual branches, with no occupation assumption on the focused
outputs. Only the gate and smoothing part needs b < 1/16. -/
theorem ordered_weak_kernel_survival (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (w : OrderedWeakFamily.{v} i γ) (occ : originalSurvival w)
    {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) :
    let K := orderedKernel.{v} i hg
    let k := powerIndex (orderedAlpha i) γ
    localSurvival K k b ∧
    (b < 1/16 → survivalGate K k b ∧
      Smoothing (transition K k b) V (modulus Y cost (1/8))) := by
  let K := orderedKernel.{v} i hg
  have actual := ordered_actual.{v} hg
  obtain ⟨starts,unit,_⟩ := actual_states actual
  let _ : ∀ t, IsMarkovKernel (K t) := atStart.markov starts
  have one : unitMean K := fun μ => (unit μ).2.2
  have ini : ∀ μ, K 0 μ = Measure.dirac μ := fun μ => (unit μ).1
  have scale := actual_scaling actual
  have surv := ordered_local_survival hg w occ hb
  refine ⟨surv,fun small => ?_⟩
  have gate := gate_of_local scale one ini ⟨hb.1,small⟩ surv
  have hc : b ∈ Ioc (0:ℝ) 1 := ⟨hb.1,hb.2.le⟩
  exact ⟨gate,smoothing_of_gate hc (heat_of_unit scale one ini b hc) gate⟩

end Unified.Local17.Physical

#check Unified.Local17.Physical.orderedAlpha
#print axioms Unified.Local17.Physical.orderedAlpha
#check Unified.Local17.Physical.orderedKernel
#print axioms Unified.Local17.Physical.orderedKernel
#check Unified.Local17.Physical.ordered_actual
#print axioms Unified.Local17.Physical.ordered_actual
#check Unified.Local17.Physical.orderedWeak
#print axioms Unified.Local17.Physical.orderedWeak
#check Unified.Local17.Physical.ordered_weak_law
#print axioms Unified.Local17.Physical.ordered_weak_law
#check Unified.Local17.Physical.OrderedWeakPair
#print axioms Unified.Local17.Physical.OrderedWeakPair
#check Unified.Local17.Physical.originalWindow
#print axioms Unified.Local17.Physical.originalWindow
#check Unified.Local17.Physical.OrderedWeakFamily
#print axioms Unified.Local17.Physical.OrderedWeakFamily
#check Unified.Local17.Physical.originalSurvival
#print axioms Unified.Local17.Physical.originalSurvival
#check Unified.Local17.Physical.orderedFullLaw
#print axioms Unified.Local17.Physical.orderedFullLaw
#check Unified.Local17.Physical.ordered_push_joint
#print axioms Unified.Local17.Physical.ordered_push_joint
#check Unified.Local17.Physical.ordered_pair_output
#print axioms Unified.Local17.Physical.ordered_pair_output
#check Unified.Local17.Physical.ordered_weak_kernel
#print axioms Unified.Local17.Physical.ordered_weak_kernel
#check Unified.Local17.Physical.ordered_white_kernel
#print axioms Unified.Local17.Physical.ordered_white_kernel
#check Unified.Local17.Physical.ordered_jump_kernel
#print axioms Unified.Local17.Physical.ordered_jump_kernel
#check Unified.Local17.Physical.ordered_local_survival
#print axioms Unified.Local17.Physical.ordered_local_survival
#check Unified.Local17.Physical.ordered_weak_kernel_survival
#print axioms Unified.Local17.Physical.ordered_weak_kernel_survival
