import Unified.Local16.StrongChoose
import Unified.Local16.StrongLaw

/- A family of graph laws can be measured directly from the comparison
bound on the original equation. This does not presuppose a Borel kernel,
or joint weak convergence of a family indexed by initial conditions. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance Section_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩


open ClockRoot
attribute [local irreducible] readCost
open G23.JointLaw (Joint IsKernel path path_agrees path_meas)

variable {E : Type} [MeasurableSpace E]
    {sol : Family E} {Q : State → ProbabilityMeasure (Joint E)}
    {ρ : Measure E} {q : State → E → Cad}
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {μ ν : State} {N : Ω → E}

theorem sample_marginal (hu : ∀ μ R, sol μ R → R = Q μ)
    {Z : Ω → Cad} (hn : Measurable N) (hz : Measurable Z)
    (hw : Swapped sol μ (P.map fun w => (N w,Z w))) :
    P.map N = (Q μ : Measure (Joint E)).snd := by
  obtain ⟨R,hR,he⟩ := hw
  rw [hu μ R hR] at he
  rw [← Measure.fst_map_swap,← he,Measure.fst,Measure.map_map measurable_fst (hn.prodMk hz)]
  rfl

theorem noise_fixed (hu : ∀ μ R, sol μ R → R = Q μ)
    (ho : HasOrderedPair sol) (μ : State) :
    (Q μ : Measure (Joint E)).snd = (Q 0 : Measure (Joint E)).snd := by
  obtain ⟨Ω,m,P,hP,N,X,Y,hn,hx,hy,h1,h2,_⟩ := ho 0 μ (by
    apply Measure.le_iff.mpr
    intro s _
    simp)
  exact (sample_marginal hu hn hy h2).symm.trans (sample_marginal hu hn hx h1)

variable [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a γ : ℝ} {b : Fixed a} {d : Driver P F a}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω}

omit [F.IsRightContinuous] in
theorem discern (hu : ∀ μ R, sol μ R → R = Q μ)
    (hm : ∀ μ, (Q μ : Measure (Joint E)).snd = ρ)
    (hq : ∀ μ, Measurable (q μ))
    (hg : ∀ μ, ∀ᵐ z ∂(Q μ : Measure (Joint E)), q μ z.2 = z.1)
    (x : Paths.WeakData P F a μ X u) (hn : Measurable N)
    (hw : Swapped sol μ (P.map fun w => (N w,path μ X w))) :
    MeasurePreserving N P ρ ∧ ∀ᵐ w ∂P, ∀ t, (q μ (N w)).val t = X t w := by
  refine ⟨⟨hn,(sample_marginal hu hn (path_meas x) hw).trans (hm μ)⟩,?_⟩
  have h₁ : ∀ᵐ z ∂P.map (fun w => (N w,path μ X w)), q μ z.1 = z.2 := by
    obtain ⟨R,hR,he⟩ := hw
    rw [he,hu μ R hR]
    exact (ae_map_iff (p:=fun z => q μ z.1 = z.2) measurable_swap.aemeasurable
      (measurableSet_eq_fun ((hq μ).comp measurable_fst) measurable_snd)).mpr (hg μ)
  have h₂ : ∀ᵐ w ∂P, q μ (N w) = path μ X w :=
    (ae_map_iff (p:=fun z => q μ z.1 = z.2) (hn.prodMk (path_meas x)).aemeasurable
      (measurableSet_eq_fun ((hq μ).comp measurable_fst) measurable_snd)).mp h₁
  filter_upwards [h₂,path_agrees x] with w he hx t
  rw [he]
  exact hx t

variable [IsProbabilityMeasure ρ]

def Estimates (b : Fixed a) (γ : ℝ) (ρ : Measure E) (q : State → E → Cad)
    (μ ν : State) : Prop :=
  (∀ᵐ z ∂ρ, q μ z ∈ energyPaths) ∧
  ∀ n : ℕ, ∀ s : Schedule b γ n,
    (∫⁻ z, readCost n (q μ z) (q ν z) ∂ρ) ≤ Price s ν μ

theorem joint_estimates (x : SchemePath d b.scheme γ μ X u) (y : SchemePath d b.scheme γ ν Y v)
    (hp : MeasurePreserving N P ρ) (hq : ∀ μ, Measurable (q μ))
    (hx : ∀ᵐ w ∂P, ∀ t, (q μ (N w)).val t = X t w)
    (hy : ∀ᵐ w ∂P, ∀ t, (q ν (N w)).val t = Y t w) :
    Estimates b γ ρ q μ ν := by
  refine ⟨support_of_solution (b:=b) x hp (hq μ) hx,fun n s => ?_⟩
  have ha : 1 ≤ a ∧ a ≤ 2 := by
    cases d with
    | white => norm_num
    | @marked δ D => exact ⟨δ.property.1.le,δ.property.2.le⟩
  have ha₀ := zero_lt_one.trans_le ha.1
  have xm := window_of_path (b:=b) x
  have ym := window_of_path (b:=b) y
  have h₁ := density_congr (X:=q μ ∘ N) (path_equation x).2.1.leftDensity hx
  have h₂ := density_congr (X:=q ν ∘ N) (path_equation y).2.1.leftDensity hy
  have hg := readCost_eq_gap (X:=q μ ∘ N) (Y:=q ν ∘ N) xm.pred ym.pred h₁ h₂
  have hmn : Measurable (fun z => (q μ z,q ν z)) := (hq μ).prodMk (hq ν)
  have hm : Measurable (fun z => readCost n (q μ z) (q ν z)) := (readCost_meas n).comp hmn
  rw [← hp.lintegral_comp hm]
  have he := window_comparison xm ym ha.1 ha.2
    ((by positivity : 0 < 1/a).le.trans (path_equation y).2.2.1)
    (path_equation y).2.2.2.le s.short s.cover
  exact (lintegral_congr_ae (hg.mono fun _ h => h n)).le.trans
    (he.trans_eq (by simp [Price,Schedule.C,Schedule.start]))

theorem kernel_from_estimates (b : Fixed a) (γ : ℝ) (ha : 0 < a) (ha' : a ≤ 2)
    (hm : ∀ μ, (Q μ : Measure (Joint E)).snd = ρ)
    (hq : ∀ μ, Measurable (q μ))
    (hg : ∀ μ, ∀ᵐ z ∂(Q μ : Measure (Joint E)), q μ z.2 = z.1)
    (he : ∀ μ ν, Estimates b γ ρ q μ ν) : IsKernel Q := by
  obtain ⟨f,hf,h⟩ := choose_family b γ ha ha' hq (ρ:=ρ) (fun μ => (he μ μ).1)
    (fun n s μ ν => (he μ ν).2 n s)
  have eq (μ : State) : (Q μ : Measure (Joint E)) = ρ.map (fun z => (f (μ,z),z)) := by
    have h₀ : ∀ᵐ z ∂(Q μ : Measure (Joint E)), f (μ,z.2) = q μ z.2 := by
      have h₁ := h μ
      rw [← hm μ,Measure.snd] at h₁
      exact ae_of_ae_map measurable_snd.aemeasurable h₁
    have h₁ : Measurable (fun z => (f (μ,z),z)) :=
      (hf.comp measurable_prodMk_left).prodMk measurable_id
    rw [← hm μ,Measure.snd,Measure.map_map h₁ measurable_snd]
    symm
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [h₀,hg μ] with z hx hy using Prod.ext (hx.trans hy) rfl
  have mf : Measurable (fun μ => (Q μ : Measure (Joint E))) := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    have hS' (μ : State) : (Q μ : Measure (Joint E)) S =
        ρ (Prod.mk μ ⁻¹' ((fun z => (f z,z.2)) ⁻¹' S)) := by
      have hmap : Measurable (fun z => (f (μ,z),z)) :=
        (hf.comp (measurable_prodMk_left (x:=μ))).prodMk measurable_id
      rw [eq μ,Measure.map_apply hmap hS]
      rfl
    simp_rw [hS']
    exact measurable_measure_prodMk_left ((hf.prodMk measurable_snd) hS)
  let K : Kernel State (Joint E) := ⟨fun μ => (Q μ : Measure (Joint E)),mf⟩
  exact ⟨mf,K,⟨fun μ => inferInstanceAs (IsProbabilityMeasure (Q μ : Measure (Joint E)))⟩,
    fun _ => rfl⟩

end Unified.Local16.Strong

#check @Unified.Local16.Strong.sample_marginal
#print axioms Unified.Local16.Strong.sample_marginal
#check @Unified.Local16.Strong.noise_fixed
#print axioms Unified.Local16.Strong.noise_fixed
#check @Unified.Local16.Strong.discern
#print axioms Unified.Local16.Strong.discern
#check @Unified.Local16.Strong.joint_estimates
#print axioms Unified.Local16.Strong.joint_estimates
#check @Unified.Local16.Strong.kernel_from_estimates
#print axioms Unified.Local16.Strong.kernel_from_estimates
