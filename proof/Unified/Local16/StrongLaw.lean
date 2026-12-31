import Unified.Local16.StrongKernel
import G23FixedLaws
import Unified.CoupleProductBase

/- Parametric disintegration, kernel uniqueness along pairs, and
preservation of original realizations for G23 path-first joint laws. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace SheTheorem
open scoped NNReal ENNReal Topology ProbabilityTheory
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance law_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩
open G23.JointLaw (Joint law path path_meas path_agrees IsKernel Regular)
open Couple (Core)

variable {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
abbrev Family (E : Type) [MeasurableSpace E] := State → ProbabilityMeasure (Joint E) → Prop

def Swapped (sol : Family E) (μ : State) (L : Measure (E × Cad)) :=
  ∃ R, sol μ R ∧ L = (R : Measure (Joint E)).map Prod.swap

def HasOrderedPair (sol : Family E) : Prop :=
  ∀ μ ν : State, μ.toMeasure ≤ ν.toMeasure →
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (N : Ω → E) (X Y : Ω → Cad), Measurable N ∧ Measurable X ∧ Measurable Y ∧
    Swapped sol μ (P.map fun w => (N w,X w)) ∧
    Swapped sol ν (P.map fun w => (N w,Y w)) ∧
    ∀ᵐ w ∂P, Dom (X w).val (Y w).val

structure RepresentsFamily (sol : Family E) (ρ : Measure E) (K : Laws E) (f : Reader E) :
    Prop where
  measurable : Measurable f
  carries : Carries K f
  unique : ∀ μ L, Swapped sol μ L → L = K μ
  law : ∀ μ, Swapped sol μ (ρ.map fun a => (a,f (μ,a)))
  ordered : ∀ μ ν : State, μ.toMeasure ≤ ν.toMeasure →
    ∀ᵐ a ∂ρ, Dom (f (μ,a)).val (f (ν,a)).val

theorem assemble {sol : Family E} {Q : State → ProbabilityMeasure (Joint E)}
    (hq : ∀ μ, sol μ (Q μ))
    (hu : ∀ μ R, sol μ R → R = Q μ)
    (hp : ∀ μ, ∃ g : E → Cad, Measurable g ∧
      ∀ᵐ z ∂(Q μ : Measure (Joint E)), g z.2 = z.1)
    (hk : IsKernel Q) (ho : HasOrderedPair sol) :
    ∃ (K : Laws E) (_ : IsMarkovKernel K) (f : Reader E),
      RepresentsFamily sol (Q 0 : Measure (Joint E)).snd K f := by
  obtain ⟨A,hA,hAQ⟩ := hk.2
  obtain ⟨f,hf,hs⟩ := select_of_graph A (by intro μ; rw [hAQ]; exact hp μ)
  let K := flipped A
  let ρ := (Q 0 : Measure (Joint E)).snd
  have hK (μ) : K μ = (Q μ : Measure (Joint E)).map Prod.swap := by
    unfold K
    rw [flipped_apply,hAQ]
  have huniq (μ L) (w : Swapped sol μ L) : L = K μ := by
    obtain ⟨R,hr,rfl⟩ := w
    rw [hu μ R hr,hK]
  have marginal {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → E}
      {X : Ω → Cad} {μ : State} (hn : Measurable N) (hx : Measurable X)
      (h : Swapped sol μ (P.map fun w => (N w,X w))) : P.map N = (K μ).fst := by
    rw [← huniq _ _ h,Measure.fst,Measure.map_map measurable_fst (hn.prodMk hx)]
    rfl
  have hρ (μ : State) : (K μ).fst = ρ := by
    obtain ⟨Ω,m,P,hP,N,X,Y,hn,hx,hy,h1,h2,_⟩ := ho 0 μ (by
      apply Measure.le_iff.mpr
      intro s _
      simp)
    rw [← marginal hn hy h2,marginal hn hx h1,hK,Measure.fst_map_swap]
  refine ⟨K,inferInstance,f,hf,hs,huniq,fun μ =>
    ⟨Q μ,hq μ,(canonical (K:=K) hf hs μ (hρ μ)).trans (hK μ)⟩,?_⟩
  intro μ ν hle
  obtain ⟨Ω,m,P,hP,N,X,Y,hn,hx,hy,h1,h2,hd⟩ := ho μ ν hle
  exact ordered_map (K:=K) hf hs hn.aemeasurable ((marginal hn hx h1).trans (hρ μ))
    (hn.prodMk hx).aemeasurable (hn.prodMk hy).aemeasurable
    (huniq _ _ h1) (huniq _ _ h2) hd

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a γ : ℝ} {μ : State} {X : Paths.Process Ω} {u : Paths.Field Ω}

omit [StandardBorelSpace E] [F.IsRightContinuous] in
theorem law_ae (x : Paths.WeakData P F a μ X u) {N : Ω → E}
    (hn : Measurable N) {k : E → Trajectory} (hm : Measurable k)
    (hc : ∀ e, IsCadlag (k e)) (hr : ∀ᵐ w ∂P, (fun t => X t w) = k (N w)) :
    ∃ g : E → Cad, Measurable g ∧
      ∀ᵐ z ∂(law P μ X N : Measure (Joint E)), g z.2 = z.1 := by
  let g : E → Cad := fun a => ⟨k a,hc a⟩
  have hg : Measurable g := hm.subtype_mk (h:=hc)
  refine ⟨g,hg,?_⟩
  change ∀ᵐ z ∂P.map (fun w => (path μ X w,N w)), g z.2 = z.1
  refine (ae_map_iff ((path_meas x).prodMk hn).aemeasurable
    (measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst)).mpr ?_
  filter_upwards [path_agrees x,hr] with w hx hw
  exact Subtype.ext (hw.symm.trans (funext hx).symm)

omit [StandardBorelSpace E] [F.IsRightContinuous] in
theorem swap_sample (x : Paths.WeakData P F a μ X u) {N : Ω → E}
    (hn : Measurable N) {sol : Family E} (h : sol μ (law P μ X N)) :
    Swapped sol μ (P.map fun w => (N w,path μ X w)) := by
  refine ⟨_,h,?_⟩
  change _ = (P.map fun w => (path μ X w,N w)).map Prod.swap
  rw [Measure.map_map measurable_swap ((path_meas x).prodMk hn)]
  rfl

def Fixed.regular (b : Fixed a) : Regular a := ⟨b.scheme,by simp [Fixed.scheme]⟩

variable {Δ : Type*} [l : MeasurableSpace Δ] {Q : Measure Δ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 l} [G.IsComplete Q] [G.IsRightContinuous]
    {Z : Paths.Process Δ} {z : Paths.Field Δ}

omit [F.IsRightContinuous] [G.IsRightContinuous] in
theorem joint_eq {A : Type*} [MeasurableSpace A] {N : Ω → A} {M : Δ → A}
    (x : Paths.WeakData P F a μ X u) (y : Paths.WeakData Q G a μ Z z)
    (hn : Measurable N) (hm : Measurable M)
    {Γ : Type*} [MeasurableSpace Γ] {R : Measure Γ} {p : Γ → Ω} {r : Γ → Δ}
    (hp : MeasurePreserving p R P) (hr : MeasurePreserving r R Q)
    (he : ∀ᵐ w ∂R, ∀ t, X t (p w) = Z t (r w)) (ha : N ∘ p =ᵐ[R] M ∘ r) :
    law P μ X N = law Q μ Z M := by
  apply ProbabilityMeasure.toMeasure_injective
  change P.map (fun w => (path μ X w,N w)) = Q.map (fun w => (path μ Z w,M w))
  have h : R.map ((fun w => (path μ X w,N w)) ∘ p) =
      R.map ((fun w => (path μ Z w,M w)) ∘ r) := by
    apply Measure.map_congr
    filter_upwards [hp.quasiMeasurePreserving.ae (path_agrees x),
      hr.quasiMeasurePreserving.ae (path_agrees y),he,ha] with w hx hy h1 h2
    exact Prod.ext (Subtype.ext (funext fun t => (hx t).trans
      ((h1 t).trans (hy t).symm))) h2
  rwa [← Measure.map_map ((path_meas x).prodMk hn) hp.measurable,
    ← Measure.map_map ((path_meas y).prodMk hm) hr.measurable,hp.map_eq,hr.map_eq] at h

variable {ρ : Measure E} {K : Laws E} [IsMarkovKernel K] {f : Reader E}
  {sol : Family E} {N : Ω → E}

omit [StandardBorelSpace E] [IsProbabilityMeasure P] [F.IsRightContinuous] [IsMarkovKernel K] in
theorem original_law (hf : RepresentsFamily sol ρ K f)
    (x : Paths.WeakData P F a μ X u) (hn : Measurable N)
    (hx : Swapped sol μ (P.map fun w => (N w,path μ X w))) :
    MeasurePreserving N P ρ ∧ ∀ᵐ w ∂P, ∀ t, (f (μ,N w)).val t = X t w := by
  have h₁ := hf.unique _ _ hx
  have h₂ := hf.unique _ _ (hf.law μ)
  have hN : P.map N = ρ := by
    have eq := congrArg Measure.fst (h₁.trans h₂.symm)
    unfold Measure.fst at eq
    rw [Measure.map_map measurable_fst
        (hn.prodMk (path_meas x)),Measure.map_map measurable_fst
        (show Measurable (fun a : E => (a,f (μ,a))) from
          measurable_id.prodMk (hf.measurable.comp measurable_prodMk_left))] at eq
    change P.map N = ρ.map id at eq
    exact eq.trans Measure.map_id
  refine ⟨⟨hn,hN⟩,?_⟩
  filter_upwards [realizes hf.carries (hn.prodMk (path_meas x)).aemeasurable h₁,
    path_agrees x] with w hw h t
  rw [hw]
  exact h t

variable {t : ℝ≥0}

omit [IsProbabilityMeasure P] in
theorem meas_mod_null {A : Type*} [MeasurableSpace A] {U : MeasurableSpace Ω}
    (hn : ∀ S : Set Ω, P S = 0 → MeasurableSet[U] S)
    {Y Z : Ω → A} (hm : Measurable[U] Y) (he : Y =ᵐ[P] Z) : Measurable[U] Z := by
  intro S hS
  have h : (Y ⁻¹' S) =ᵐ[P] (Z ⁻¹' S) :=
    he.mono fun w hw => by simp only [mem_preimage,hw]
  rw [← symmDiff_symmDiff_cancel_left (Y ⁻¹' S) (Z ⁻¹' S)]
  exact (hm hS).symmDiff (hn _ (measure_symmDiff_eq_zero_iff.mpr h))

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem adapted_to_past {U V : MeasurableSpace Ω} (hu : U ≤ m)
    (hn : ∀ S : Set Ω, P S = 0 → MeasurableSet[V] S)
    (hc : ∀ g : Ω → ℝ, Integrable g P → Measurable[F t] g →
      P[g | U] =ᵐ[P] P[g | V])
    (ha : Measurable[F t] (X t)) (hx : Measurable[U] (X t)) : Measurable[V] (X t) := by
  intro S hS
  let B := X t ⁻¹' S
  let g := B.indicator (fun _ => (1:ℝ))
  have h₁ : Measurable[F t] g := measurable_const.indicator (ha hS)
  have h₂ : Measurable[U] g := measurable_const.indicator (hx hS)
  have hi : Integrable g P := (integrable_const (1:ℝ)).indicator (hu _ (hx hS))
  have he := hc g hi h₁
  rw [condExp_of_stronglyMeasurable hu h₂.stronglyMeasurable hi] at he
  have hV : Measurable[V] (P[g | V]) := stronglyMeasurable_condExp.measurable
  have hg : Measurable[V] g := meas_mod_null (m:=m) (P:=P) (U:=V) hn hV he.symm
  have hB : g ⁻¹' {1} = B := by ext w; by_cases h : w ∈ B <;> simp [g,h]
  have hB' := hg (measurableSet_singleton 1)
  rw [hB] at hB'
  exact hB'

end Unified.Local16.Strong

#check Unified.Local16.Strong.graph_dirac
#print axioms Unified.Local16.Strong.graph_dirac
#check Unified.Local16.Strong.select_of_graph
#print axioms Unified.Local16.Strong.select_of_graph
#check Unified.Local16.Strong.restart_of_weak
#print axioms Unified.Local16.Strong.restart_of_weak
#check Unified.Local16.Strong.restart_input
#print axioms Unified.Local16.Strong.restart_input
#check Unified.Local16.Strong.assemble
#print axioms Unified.Local16.Strong.assemble
#check Unified.Local16.Strong.law_ae
#print axioms Unified.Local16.Strong.law_ae
#check Unified.Local16.Strong.swap_sample
#print axioms Unified.Local16.Strong.swap_sample
#check Unified.Local16.Strong.joint_eq
#print axioms Unified.Local16.Strong.joint_eq
#check Unified.Local16.Strong.original_law
#print axioms Unified.Local16.Strong.original_law
#check Unified.Local16.Strong.meas_mod_null
#print axioms Unified.Local16.Strong.meas_mod_null
#check Unified.Local16.Strong.adapted_to_past
#print axioms Unified.Local16.Strong.adapted_to_past
