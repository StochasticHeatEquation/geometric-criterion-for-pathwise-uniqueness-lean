import FarLabel
open MeasureTheory Filter Set Group06.Disjoint
open scoped ENNReal NNReal
noncomputable section
namespace FarPair
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K C c h : ℝ}
variable (e f : Label P F q H a K C c h) {v : ℝ≥0}

open SheTheorem Unified.Stable
variable [F.IsComplete P] [F.IsRightContinuous]

def Walsh (W : WhiteNoise P F) : Prop :=
  ∀ v ∈ Icc e.t 2, ∃ (g : ℝ≥0 → Ω → ℝ → ℝ) (hg : PredictableField F g)
      (hi : LocallySquareIntegrable P g),
    (∀ᵐ z ∂(volume : Measure ℝ).prod (P.prod (volume : Measure ℝ)),
      z.1.toNNReal ∈ Ioc e.t v → z.2.2 ∉ e.J z.1.toNNReal → zeroExtendField g z = 0) ∧
    ∀ᵐ z ∂P, ∀ r ∈ Icc e.t v, e.X v r z = e.X v e.t z +
        (localIntegral W hg hi r z - localIntegral W hg hi e.t z)

def Stable {α : Index} (D : MarkedPRM α P F) : Prop :=
  ∀ v ∈ Icc e.t 2, ∃ (g : Ω × Point → ℝ) (I : ℝ≥0 → Ω → ℝ),
    Compensated D g I ∧
    (∀ᵐ z ∂P.prod (intensity α), z.2.1 ∈ Ioc e.t v → z.2.2.1 ∉ e.J z.2.1 → g z = 0) ∧
    ∀ᵐ z ∂P, ∀ r ∈ Icc e.t v, e.X v r z = e.X v e.t z + (I r z - I e.t z)

def Shared : Prop := (∃ W : WhiteNoise P F, Walsh e W ∧ Walsh f W) ∨
   ∃ (α : Index) (D : MarkedPRM α P F), Stable e D ∧ Stable f D

theorem common (ht : e.t ≤ f.t) (hv : v ∈ Icc f.t 2) (hs : Shared e f)
    (hd : ∀ r ∈ Ioc f.t v, Disjoint (e.J r) (f.J r)) :
    ProductResult P F f.t v (e.X v) (f.X v) := by
  have he : v ∈ Icc e.t 2 := ⟨ht.trans hv.1,hv.2⟩
  have hx := e.xm v he f.t ⟨ht,hv.1⟩
  have hy := f.xm v hv f.t ⟨le_rfl,hv.1⟩
  have sub : Ioc f.t v ⊆ Ioc e.t v := Ioc_subset_Ioc ht le_rfl
  have hn : ∀ᵐ z ∂P, ∀ r ∈ Icc f.t v, 0 ≤ e.X v r z ∧ 0 ≤ f.X v r z := by
    filter_upwards [e.xn v he,f.xn v hv] with z l r
    exact fun u hu => ⟨l u ⟨ht.trans hu.1,hu.2⟩,r u hu⟩
  have restart (I : ℝ≥0 → Ω → ℝ)
      (h : ∀ᵐ z ∂P, ∀ r ∈ Icc e.t v, e.X v r z = e.X v e.t z + (I r z - I e.t z)) :
      ∀ᵐ z ∂P, ∀ r ∈ Icc f.t v, e.X v r z = e.X v f.t z + (I r z - I f.t z) := by
    filter_upwards [h] with z hz
    intro r hr
    linarith [hz r ⟨ht.trans hr.1,hr.2⟩,hz f.t ⟨ht,hv.1⟩]
  rcases hs with ⟨W,l,r⟩|⟨α,D,l,r⟩
  · obtain ⟨g,p,i,u,b⟩ := l v he
    obtain ⟨g',p',i',u',b'⟩ := r v hv
    exact walshOn W hv.1 p p' i i' e.J f.J hd (u.mono fun z h h' => h (sub h'))
      u' hx hy hn (restart _ b) b'
  · obtain ⟨g,I,i,u,b⟩ := l v he
    obtain ⟨g',I',i',u',b'⟩ := r v hv
    exact stableOn hv.1 i i' e.J f.J hd (u.mono fun z h h' => h (sub h'))
      u' hx hy hn (restart I b) b'

#print axioms common
end FarPair
