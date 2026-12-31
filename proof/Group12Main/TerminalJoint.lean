import Group12Main.TerminalLimit
/- A route through finite terminal approximations. There is no assumed
   limiting gap driver, pathwise tightness or martingale representation. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local17 Unified.Local17.Physical
open scoped NNReal ENNReal BoundedContinuousFunction
namespace SHEUnified.Group12.Terminal
local instance : BorelSpace FM := Theory15.stateBorel
local instance : SecondCountableTopology FM := Theory15.stateSecondCountable
attribute [local instance] fm_regular fm_metrizable
variable {X U : ProbabilityMeasure FM} {A L : ℝ} {q : ℕ → Coupling} {p : Coupling}

open SHEUnified.Group12.Increment
open SHEUnified.Group12.Drift (translated_heat)
variable {K : Law} {i : Option Stable.Index} {α γ b t s k : ℝ}

def marginal {i : Option Stable.Index} {γ : ℝ}
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (μ : FM) : ProbabilityMeasure FM := by
  have actual := ordered_actual.{0} hg
  letI := atStart.markov (actual_states actual).1 1
  exact ⟨orderedKernel.{0} i hg 1 μ,inferInstance⟩

def Criterion (α γ : ℝ) : Prop :=
  ∀ i : Option Stable.Index, orderedAlpha i = α →
    ∀ hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1,
    ∀ L : ℝ, 0 < L → ∃ B : ℝ, 0 ≤ B ∧
    ∀ ν δ : FM, ν ≠ 0 → δ ≠ 0 → Unified.Local17.Physical.moment δ 4 < 1 → Unified.Local17.Physical.moment δ 4 < Unified.Local17.Physical.moment ν 4 →
      stages (marginal hg (ν+δ)) (marginal hg ν) L (B * Unified.Local17.Physical.moment δ 4)

set_option maxHeartbeats 140000 in
theorem push_pair (p : Measure (FM × FM)) [IsProbabilityMeasure p]
    (hs : 0 < s) (ν δ : FM) (R : ℝ)
    (x : p.map Prod.fst = K (1-s).toNNReal (ν+δ))
    (u : p.map Prod.snd = K (1-s).toNNReal ν)
    (o : ∀ᵐ z ∂p, z ∈ ordered)
    (e : p.real (occupiedGap (Real.sqrt s * R)) ≤ A) :
    ∃ q, orderedFullLaw K k s (ν+δ) ν q ∧ q.real (agree R)ᶜ ≤ A := by
  have eq : ∀ᵐ z ∂p, z.1 = z.2 + variation z.1 z.2 := o.mono fun _ h => ordered_sum h
  obtain ⟨q,law,rd⟩ := ordered_push_joint (K := K) (s := s) (μ := ν+δ) (ν := ν)
    (P := p) (X := Prod.fst) (U := Prod.snd) (Z := fun z => variation z.1 z.2) hs k
    ⟨measurable_fst,x⟩ ⟨measurable_snd,u⟩ eq
  exact ⟨q,law,(rd R).trans_le e⟩

set_option maxHeartbeats 140000 in
theorem lift_measure (h : achieved X U L A) :
    ∃ p : Measure (FM × FM), IsProbabilityMeasure p ∧ p.map Prod.fst = X.toMeasure ∧
      p.map Prod.snd = U.toMeasure ∧ (∀ᵐ z ∂p, z ∈ ordered) ∧ p.real (occupiedGap L) ≤ A := by
  obtain ⟨p,x,u,o,e⟩ := h
  refine ⟨p.toMeasure,inferInstance,?_,?_,o,e⟩
  · rw [← x,ProbabilityMeasure.toMeasure_map]
  · rw [← u,ProbabilityMeasure.toMeasure_map]

set_option maxHeartbeats 140000 in
theorem achieved_joint (scale : scaling K k)
    (ht : 0 < t) (hs : 0 < s) (et : 1-b = t) (es : t*s = b)
    (ν δ : FM) (R : ℝ)
    (ex : X.toMeasure = K 1 (focus t k 0 ν + focus t k 0 δ))
    (eu : U.toMeasure = K 1 (focus t k 0 ν))
    (h : achieved X U (Real.sqrt s * R) A) :
    ∃ p, orderedFullLaw K k b (ν+δ) ν p ∧ p.real (agree R)ᶜ ≤ A := by
  let J := rescaled K k t
  obtain ⟨p,pr,mx,mu,o,e⟩ := lift_measure h
  have upper : p.map Prod.fst = J (1-s).toNNReal (ν+δ) := by
    change _ = K 1 (focus t k 0 (ν+δ))
    rw [focus_sum,mx,ex]
  have lower : p.map Prod.snd = J (1-s).toNNReal ν := mu.trans eu
  obtain ⟨q,⟨pr',qx,qu,ord⟩,rd⟩ := push_pair (K:=J) (k:=k) p hs ν δ R upper lower o e
  have law := restore_law scale ht hs et es
  exact ⟨q,⟨pr',qx.trans (law _),qu.trans (law _),ord⟩,rd⟩

set_option maxHeartbeats 440000 in
theorem local_stages (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (h : Criterion (orderedAlpha i) γ) (hb : b ∈ Ioo (0:ℝ) 1) :
    localSurvival (orderedKernel.{0} i hg) (powerIndex (orderedAlpha i) γ) b := by
  let t := 1-b
  let s := b/t
  let k := powerIndex (orderedAlpha i) γ
  have ht : t ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr hb.2,sub_le_self _ hb.1.le⟩
  have hs : 0 < s := div_pos hb.1 ht.1
  have es : t*s = b := mul_div_cancel₀ b ht.1.ne'
  intro R pr
  let L := Real.sqrt s*R
  obtain ⟨B,pb,bill⟩ := h i rfl hg L (by unfold L; positivity)
  obtain ⟨D,pd,easy⟩ := unit_automatic hg L
  obtain ⟨C,pc,heat⟩ := translated_heat ht k 0
  have bm : 0 ≤ max B D := pb.trans (le_max_left ..)
  refine ⟨max B D*C,mul_nonneg bm pc,?_⟩
  intro μ ν le ne
  let δ := variation μ ν
  have sum : ν+δ = μ := by
    apply Subtype.ext
    rw [add_comm]
    exact variation_add_of_order le
  have nd : δ ≠ 0 := fun e => ne (sum.symm.trans (by rw [e,add_zero]))
  let x := focus t k 0 ν
  let y := focus t k 0 δ
  have ny : y ≠ 0 := focus_nonzero ht.1 k nd
  have cost : max B D * Unified.Local17.Physical.moment y 4 ≤ max B D * C * gap μ ν := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (heat δ) bm
  have mp := tail_nonneg y 4
  by_cases trivialCase : 1 ≤ Unified.Local17.Physical.moment y 4 ∨ Unified.Local17.Physical.moment x 4 ≤ Unified.Local17.Physical.moment y 4
  · let w := Theory09.ordered_power_weak_family hg x y ny
    obtain ⟨q,hq,eq⟩ := pair_joint (ν := ν) (b := b) hg nd ht.1 hs rfl es w
    rw [sum] at hq
    refine ⟨q,hq.1,hq.2.1,hq.2.2.1,hq.2.2.2,?_⟩
    exact (eq R).trans_le ((easy x y ny trivialCase w).trans
      ((mul_le_mul_of_nonneg_right (le_max_right ..) mp).trans cost))
  have small := lt_of_not_ge (show ¬1 ≤ Unified.Local17.Physical.moment y 4 from fun a => trivialCase (.inl a))
  have less := lt_of_not_ge (show ¬Unified.Local17.Physical.moment x 4 ≤ Unified.Local17.Physical.moment y 4 from fun a => trivialCase (.inr a))
  have nx : x ≠ 0 := by
    intro e
    rw [e,Unified.Local17.Physical.moment_zero] at less
    exact less.not_ge mp
  have ex := extract (mul_nonneg pb mp) (bill x y nx ny small less)
  obtain ⟨q,hq,eq⟩ := achieved_joint (actual_scaling (ordered_actual.{0} hg)) ht.1 hs rfl es ν δ R (X := marginal hg (x+y)) (U := marginal hg x) rfl rfl ex
  rw [sum] at hq
  exact ⟨q,hq.1,hq.2.1,hq.2.2.1,hq.2.2.2,eq.trans
    ((mul_le_mul_of_nonneg_right (le_max_left ..) mp).trans cost)⟩

theorem local_from_stages (actual : actualLaw.{0} K α γ)
    (h : Criterion α γ) (hb : b ∈ Ioo (0:ℝ) 1) :
    localSurvival K (powerIndex α γ) b := by
  rcases actual with ⟨hg,rfl,rfl,_⟩ | ⟨e,hg,rfl,rfl,_⟩
  · exact local_stages (i := none) hg h hb
  · exact local_stages (i := some e) hg h hb

end SHEUnified.Group12.Terminal
end

#print axioms SHEUnified.Group12.Terminal.achieved_joint
#print axioms SHEUnified.Group12.Terminal.local_stages
#print axioms SHEUnified.Group12.Terminal.local_from_stages
