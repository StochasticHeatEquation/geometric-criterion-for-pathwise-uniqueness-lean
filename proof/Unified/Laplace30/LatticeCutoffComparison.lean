import Unified.Laplace30.OrderPhysicalGrids

/-!
V8 lattice-cutoff-comparison-proof.
Statement a72b7037f6289118b96b26f8093fdc283a0b91d892a9a6eef57a2f8d23be9192
Proof     0149831505a7ff649435ce79669fc5c53146b026a32b5ec1ea0089b273547e7e

Use the actual white or marked system and an independent nonexplosive
chain. The chain can be chosen before the two finite vectors and the
terminal time. The error is integrable at each time and in time.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace Unified.Laplace30.DualOrder
open Local16.RootAux (Admissible)
open Local16.ClockRoot (Driver)
open Local16.Strong (Fixed)
open Theory12 (zeroOutside)
open Theory14.Dual (Model)
open SHEUnified.R3 (Start canonical_killed_family)
open Unified.Laplace30.DualOrder.Lattice (Profile Family Strong Space Q vector_mem)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {d : Driver P F α} {b : Fixed α} {a : Admissible α γ}
    {Y : GridFamily Ω}

namespace CutoffComparison

def H (D : Finset ℤ) (l : ℝ) (u w : Profile) : ℝ :=
  Real.exp (-(l * ∑ i ∈ D, u i * w i))

def A (ξ γ α r : ℝ) : ℝ := ((r + ξ)^γ - ξ^γ)^α

def Aε (κ : Measure ℝ) (ε r : ℝ) : ℝ :=
  ∫ z in Ici ε, Real.exp (-(r * z)) - 1 + r * z ∂κ

def R (D : Finset ℤ) (l : ℝ) (e : Profile) (ξ γ α : ℝ) (κ : Measure ℝ)
    (ε : ℝ) (u w : Profile) : ℝ :=
  l * H D l u w * ∑ i ∈ D, e i * (w i)^α * (A ξ γ α (u i) - Aε κ ε (u i))

/-- No sequence of cutoffs and no choice of a distinguished representing measure. -/
def system (b : Fixed α) (a : Admissible α γ) (k : ℕ)
    (κ : Measure ℝ) (hκ : Represents κ b.ξ α γ) (ε : ℝ) (hε : 0 < ε) :
    Model (domain k) :=
  ⟨mesh k, ε, α, mesh_pos k, hε, a.lower, activity b.A k, activity_binary b.A k,
    κ, hκ.above hε⟩

/-- Both expectations and the complete integral with the independent product law.
The convention for v - s uses nonnegative time on the closed interval [0,v]. -/
def Formula (P : Measure Ω) (Y : GridFamily Ω) (b : Fixed α) (a : Admissible α γ)
    (k : ℕ) (κ : Measure ℝ) (hκ : Represents κ b.ξ α γ) (ε : ℝ) (hε : 0 < ε)
    (V : Family (system b a k κ hκ ε hε)) : Prop :=
  let L := system b a k κ hκ ε hε
  ∀ x f : Lattice.Vector (domain k), 0 ≤ x → ∀ (hf : 0 ≤ f) (v : ℝ≥0), 0 < v →
    let x₀ := zeroOutside (domain k) x
    let f₀ : Start (domain k) := ⟨zeroOutside (domain k) f, vector_mem hf⟩
    let X := Y k x₀
    let g := fun (s : ℝ) (z : Ω × Space L) =>
      R (domain k) (mesh k) (activity b.A k) b.ξ γ α κ ε (X s z.1)
        (V f₀ (((v : ℝ) - s).toNNReal, z.2))
    let E := fun s => ∫ z, g s z ∂P.prod (Q L)
    (∫ ω, H (domain k) (mesh k) (X v ω) f₀.val ∂P) -
      (∫ η, H (domain k) (mesh k) x₀ (V f₀ (v,η)) ∂Q L) =
      (∫ s in (0 : ℝ)..(v : ℝ), E s) ∧
    0 ≤ (∫ s in (0 : ℝ)..(v : ℝ), E s) ∧
    IntervalIntegrable E volume 0 (v : ℝ) ∧
    ∀ s ∈ Icc (0 : ℝ) (v : ℝ), Integrable (g s) (P.prod (Q L)) ∧
      ∀ᵐ z ∂P.prod (Q L), 0 ≤ g s z

end CutoffComparison

open CutoffComparison (system Formula)
set_option maxHeartbeats 1600000

/-- Every realization of the original grid laws and every strong family on
the independent Poisson space satisfy the exact comparison. -/
theorem ActualGrids.lattice_cutoff_comparison (h : ActualGrids Y d b a) (k : ℕ)
    (κ : Measure ℝ) (hκ : Represents κ b.ξ α γ) (ε : ℝ) (hε : 0 < ε)
    (V W : Family (system b a k κ hκ ε hε)) (hV : Strong (system b a k κ hκ ε hε) V W) :
    Formula P Y b a k κ hκ ε hε V := by
  let L := system b a k κ hκ ε hε
  unfold Formula
  dsimp only
  intro x f hx hf v hv
  let x₀ := zeroOutside (domain k) x
  let f₀ : Start (domain k) := ⟨zeroOutside (domain k) f, vector_mem hf⟩
  have h₀ := vector_mem hx
  have c := h.cutoff k hv L rfl rfl (fun _ _ => rfl) hκ f₀
  have eq := c.1 V W hV x₀ h₀
  have sign := sub_nonneg.mpr (c.2.1 V W hV x₀ h₀)
  rw [eq] at sign
  have rep : Theory13.DC30.Represents κ b.ξ γ α := fun r hr =>
    ⟨(hκ.identity r hr).1,(hκ.identity r hr).2.symm⟩
  have ev := h.evolution hv k
  have hw := Lattice.dual_law hV f₀ v
  refine ⟨eq,sign,?_,?_⟩
  · have hc := Theory13.DC30.defect_continuous (mesh_pos k) (zero_lt_one.trans a.lower).le
      a.upper b.pos a.pos.le a.sub.le hε (activity_binary b.A k) rep
      (ev.law x₀ h₀) hw
    exact (hc.comp (f := fun s : ℝ => (s,(v : ℝ) - s)) (s := Icc 0 (v : ℝ))
      (by fun_prop) (fun _ hs => ⟨hs,sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩)
      ).intervalIntegrable_of_Icc v.coe_nonneg
  · intro s hs
    have ht : (s,(v : ℝ) - s) ∈ Theory13.DC30.square v :=
      ⟨hs,sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
    constructor
    · have hi := fun {C : ℝ → ℝ} (hc : Theory13.DC30.Choice κ ε b.ξ γ α C) =>
        (Theory13.DC30.all_integrals (mesh_pos k) (zero_lt_one.trans a.lower).le a.upper
          b.pos a.pos.le a.sub.le hε (activity_binary b.A k) rep
          (ev.law x₀ h₀) hw (ev.moment x₀ h₀) (Lattice.dual_moment hV f₀ v) hc).law _ ht
      have h1 := hi (C := Theory13.exponent b.ξ γ α) (.inl rfl)
      have h2 := hi (C := Theory13.truncated κ ε) (.inr rfl)
      refine (h1.sub h2).congr (ae_of_all _ fun z => ?_)
      exact Theory13.action_sub _ _ _ _ _ _ _ _
    · filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := Q L)).ae
        ((ev.law x₀ h₀).positive s hs)] with z hz
      exact (Theory13.DC30.defect_bound (ε := ε) (mesh_pos k)
        (zero_lt_one.trans a.lower).le a.upper b.pos a.pos.le a.sub.le
        (activity_binary b.A k) rep hz
        (fun i _ => (hV.nonnegative f₀ (((v : ℝ) - s).toNNReal,z.2) i).1)).1

/-- A physical family is available on the supplied driver before all other
choices. For each grid, representing measure and cutoff, the independent
chain exists simultaneously for every start and every positive horizon. -/
theorem lattice_cutoff_comparison_proof (d : Driver P F α) (b : Fixed α)
    (a : Admissible α γ) :
    ∃ Y, ActualGrids Y d b a ∧
      ∀ (k : ℕ) (κ : Measure ℝ) (hκ : Represents κ b.ξ α γ) (ε : ℝ) (hε : 0 < ε),
        let L := system b a k κ hκ ε hε
        (∃ V W : Family L, Strong L V W) ∧
        ∀ V W : Family L, Strong L V W → Formula P Y b a k κ hκ ε hε V := by
  obtain ⟨Y,h⟩ := physical_grids d b a
  refine ⟨Y,h,?_⟩
  intro k κ hκ ε hε
  exact ⟨(canonical_killed_family (system b a k κ hκ ε hε)).2.2.2.2.2,
    h.lattice_cutoff_comparison k κ hκ ε hε⟩

end Unified.Laplace30.DualOrder
end
