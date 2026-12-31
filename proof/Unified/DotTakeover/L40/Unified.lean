import Unified.DotTakeover.L40.Interfaces

/-!
Conditional integration of dimension-proof, critical-proof and separation-proof.
The named paired inputs correspond to the Gaussian and marked-PRM cases of
each component. The existence and fixed-slice clauses are discharged here.
-/
noncomputable section
open MeasureTheory Set Filter Unified SheTheorem SHEClosed.Joint SHEClosed.Actual.Regularity
open scoped NNReal ENNReal Topology
namespace SHEUnified.L40

universe w
local notation "FM" => FiniteMeasure ℝ
variable {α γ ρ D : ℝ} {a : Stable.Index} {μ : FM}

/-- This transfer takes place inside a single sample point. -/
theorem allOfOne {ν : FM} (h : OneVersion D ν) : AllVersions D ν := by
  obtain ⟨f,hf,df⟩ := h
  refine ⟨⟨f,hf⟩,?_⟩
  intro g hg
  have he : g = f := Paths.density_unique hg.1 hf.1 (hg.2.symm.trans hf.2)
  rw [he]
  exact df

/-- Adapter for the all-open-sets conclusion in DriverDimension. -/
theorem oneOfOpen {ν : FM}
    (h : (∃ f : ℝ → ℝ≥0, Continuous f ∧ (ν : Measure ℝ) = Paths.densityMeasure f) ∧
      ∀ f : ℝ → ℝ≥0, Continuous f → (ν : Measure ℝ) = Paths.densityMeasure f →
        ∀ I : Set ℝ, IsOpen I → (frontier {y | (f y : ℝ) = 0} ∩ I).Nonempty →
          dimH (frontier {y | (f y : ℝ) = 0} ∩ I) = ENNReal.ofReal D) :
    OneVersion D ν := by
  obtain ⟨⟨f,c,e⟩,d⟩ := h
  exact ⟨f,⟨c,e⟩,fun I hi _ => d f c e I hi⟩

/-- Agreement with the return observable in CriticalBridge. -/
theorem returnRead (ν : FM) (k h : ℝ) :
    CriticalGeometry.returnTest (h^(-k) * HeatStart.evolve ν h 0) =
      let Z := h^(-k) * ∫ y, heatKernel h y ∂(ν : Measure ℝ)
      Z * Real.exp (-Z) := by
  simp only [CriticalGeometry.returnTest,HeatStart.evolve,zero_sub,heatKernel_neg]

theorem whiteStart (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) : WhiteStart.{w} γ := by
  intro μ hm
  refine ⟨?_,?_⟩
  · obtain ⟨S,m,P,p,F,c,r,W,X,u,s⟩ := gaussian_exists μ hm hg hg'
    exact ⟨S,m,P,p,F,r,c,W,X,u,s.weakSolution⟩
  · intro S m P p F r c W X u s t ht
    obtain ⟨f,_,hf⟩ := gaussian_fixed s t ht
    exact hf.mono fun ω hω => ⟨fun x => f x ω,hω⟩

theorem jumpStart (hg : 1/a.val ≤ γ) (hg' : γ < 1) : JumpStart.{w} a γ := by
  intro μ hm
  refine ⟨?_,?_⟩
  · obtain ⟨S,m,P,p,F,c,r,N,X,u,s⟩ := stable_exists μ a hm hg hg'
    exact ⟨S,m,P,p,F,r,c,N,X,u,s.weakSolution⟩
  · intro S m P p F r c N X u s t ht
    obtain ⟨f,_,hf⟩ := stable_fixed s t ht
    exact hf.mono fun ω hω => ⟨fun x => f x ω,hω⟩

theorem whiteUnique_iff (hm : μ ≠ 0) :
    WhiteUnique.{w} γ μ ↔ Gaussian.PathwiseUnique.{w} γ μ := by
  constructor
  · intro h S m P p F r c W X Y u v sx sy
    exact h W sx.weakSolution sy.weakSolution
  · intro h S m P p F r c W X Y u v sx sy
    exact h W ((gaussian_iff hm).mpr sx) ((gaussian_iff hm).mpr sy)

theorem jumpUnique_iff (hm : μ ≠ 0) :
    JumpUnique.{w} a γ μ ↔ Stable.SameNoise.{w} a γ μ true := by
  simp only [Stable.SameNoise,ite_true]
  constructor
  · intro h S m P p F r c N X Y u v sx sy
    exact h N sx.weakSolution sy.weakSolution
  · intro h S m P p F r c N X Y u v sx sy
    exact h N ((stable_iff hm).mpr sx) ((stable_iff hm).mpr sy)

/-- The strict alternative is used only to exclude uniqueness below one. -/
theorem iffOfSplit {U : Prop} (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1/α ≤ γ) (hg' : γ < 1)
    (closedSide : 1 ≤ scaling α γ + ρ → U)
    (openSide : scaling α γ + ρ < 1 → ¬ U) :
    U ↔ 1-2*ρ ≤ (3-α) / (α*(1-γ)) - 1 := by
  rw [CriticalGeometry.threshold ha ha' hg hg']
  change U ↔ 1 ≤ scaling α γ + ρ
  exact ⟨fun hu => le_of_not_gt fun hs => openSide hs hu,closedSide⟩

theorem whiteOfComponents (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (dim : WhiteDimension.{w} γ) (crit : WhiteCritical.{w} γ)
    (sep : WhiteSeparation.{w} γ) :
    ∃ D : ℝ, 0 < D ∧ D < 1 ∧ ∀ μ : FM, μ ≠ 0 → WhiteCase.{w} γ D μ := by
  have start := whiteStart.{w} hg hg'
  obtain ⟨ρ,e⟩ := dim start
  refine ⟨1-2*ρ,by linarith [e.2.1],by linarith [e.1],?_⟩
  intro μ hm
  refine ⟨(start μ hm).1,?_,?_⟩
  · intro S m P p F r c W X u s t ht
    exact (e.2.2.2 μ hm W s t ht).mono fun _ hv => allOfOne hv
  · rw [whiteUnique_iff hm]
    exact iffOfSplit (by norm_num : (1:ℝ) < 2) le_rfl hg hg'
      (fun hc => crit ρ e hc μ hm) (fun hs => (sep ρ e hs μ hm).not_unique)

theorem jumpOfComponents (hg : 1/a.val ≤ γ) (hg' : γ < 1)
    (dim : JumpDimension.{w} a γ) (crit : JumpCritical.{w} a γ)
    (sep : JumpSeparation.{w} a γ) :
    ∃ D : ℝ, 0 < D ∧ D < 1 ∧ ∀ μ : FM, μ ≠ 0 → JumpCase.{w} a γ D μ := by
  have start := jumpStart.{w} hg hg'
  obtain ⟨ρ,e⟩ := dim start
  refine ⟨1-2*ρ,by linarith [e.2.1],by linarith [e.1],?_⟩
  intro μ hm
  refine ⟨(start μ hm).1,?_,?_⟩
  · intro S m P p F r c N X u s t ht
    exact (e.2.2.2 μ hm N s t ht).mono fun _ hv => allOfOne hv
  · rw [jumpUnique_iff hm]
    refine iffOfSplit a.property.1 a.property.2.le hg hg' (fun hc => crit ρ e hc μ hm) ?_
    intro hs
    simpa only [Stable.SameNoise,ite_true,Couple.JumpPathwiseUnique] using
      (sep ρ e hs μ hm).not_unique

/-- Conditional assembly. Each of the three component proofs has two noise cases. -/
theorem unifiedOfComponents
    (dimW : ∀ γ : ℝ, 1/2 ≤ γ → γ < 1 → WhiteDimension.{w} γ)
    (dimN : ∀ (a : Stable.Index) (γ : ℝ), 1/a.val ≤ γ → γ < 1 → JumpDimension.{w} a γ)
    (critW : ∀ γ : ℝ, 1/2 ≤ γ → γ < 1 → WhiteCritical.{w} γ)
    (critN : ∀ (a : Stable.Index) (γ : ℝ), 1/a.val ≤ γ → γ < 1 → JumpCritical.{w} a γ)
    (sepW : ∀ γ : ℝ, 1/2 ≤ γ → γ < 1 → WhiteSeparation.{w} γ)
    (sepN : ∀ (a : Stable.Index) (γ : ℝ), 1/a.val ≤ γ → γ < 1 → JumpSeparation.{w} a γ) :
    PaperTheorem.{w} := by
  intro α γ ha ha' hg hg'
  rcases lt_or_eq_of_le ha' with h | h
  · let d : Stable.Index := ⟨α,ha,h⟩
    obtain ⟨D,hD,uD,result⟩ := jumpOfComponents (a := d) hg hg'
      (dimN d γ hg hg') (critN d γ hg hg') (sepN d γ hg hg')
    refine ⟨D,hD,uD,?_⟩
    intro μ hm
    rw [AtIndex,dif_pos h]
    exact result μ hm
  · subst α
    obtain ⟨D,hD,uD,result⟩ := whiteOfComponents hg hg'
      (dimW γ hg hg') (critW γ hg hg') (sepW γ hg hg')
    refine ⟨D,hD,uD,?_⟩
    intro μ hm
    rw [AtIndex,dif_neg (lt_irrefl (2:ℝ))]
    exact result μ hm

end SHEUnified.L40
