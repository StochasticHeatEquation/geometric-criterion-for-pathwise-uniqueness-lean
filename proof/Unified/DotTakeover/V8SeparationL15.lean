import Unified.DotTakeover.V8Separation
import Unified.L15Boundary.LiteralReturn

/-!
Compatibility with the L15 literal return and boundary interfaces.
All changes of density and of open sets are made at a single sample point.
-/
noncomputable section
open MeasureTheory Set Filter Unified SheTheorem SHEClosed.Joint
open scoped NNReal ENNReal Topology
namespace SHEUnified.OriginalSeparation
open L40
universe w d v z
local notation "FM" => FiniteMeasure ℝ

variable {α γ ρ σ k D : ℝ} {a : Stable.Index} {ν : FM}

/-- A point of the intersection lies in a smaller open interval.  The upper
bound comes from the open interval consisting of the whole line. -/
theorem all_open_sets {Γ : Set ℝ}
    (h : ∀ I : Set ℝ, IsOpen I → I.OrdConnected → (Γ ∩ I).Nonempty →
      dimH (Γ ∩ I) = ENNReal.ofReal D) (U : Set ℝ) (ho : IsOpen U)
    (hu : (Γ ∩ U).Nonempty) : dimH (Γ ∩ U) = ENNReal.ofReal D := by
  obtain ⟨x,hx,ux⟩ := hu
  obtain ⟨l,r,mem,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds ux)
  have large := h univ isOpen_univ ordConnected_univ ⟨x,hx,mem_univ x⟩
  have small := h (Ioo l r) isOpen_Ioo ordConnected_Ioo ⟨x,hx,mem⟩
  exact le_antisymm
    ((dimH_mono (inter_subset_inter_right Γ (subset_univ U))).trans_eq large)
    (small.symm.trans_le (dimH_mono (inter_subset_inter_right Γ sub)))

theorem local_iff {S : Type w} [MeasurableSpace S] {P : Measure S}
    {X : Paths.Process S} {t : ℝ} :
    BoundaryFive.LocalDimension P X t D ↔ ∀ᵐ ω ∂P, OneVersion D (X t.toNNReal ω) := by
  constructor
  · exact fun h => h.mono fun _ hv => oneOfOpen hv
  · intro h
    filter_upwards [h] with ω hw
    obtain ⟨exist,all⟩ := allOfOne hw
    exact ⟨exist, fun f hf eq => all_open_sets (all f ⟨hf,eq⟩)⟩

theorem white_return_iff :
    BoundaryFive.SomeReturn.{w} 2 γ ρ ↔ WhiteReturn.{w} γ ρ := by
  constructor
  · rintro ⟨S,m,P,p,F,r,c,X,u,sol,A,B,h,hA,hB,hp,hu,bd⟩
    rcases sol with ⟨W,_,sw⟩ | ⟨j,N,e,_⟩
    · refine ⟨S,m,P,p,F,r,c,W,X,u,sw,A,B,h,hA,hB,hp,hu,?_⟩
      intro t ht le
      simpa only [returnRead] using bd t ht le
    · exact (j.property.2.ne e.symm).elim
  · rintro ⟨S,m,P,p,F,r,c,W,X,u,sw,A,B,h,hA,hB,hp,hu,bd⟩
    refine ⟨S,m,P,p,F,r,c,X,u,Or.inl ⟨W,rfl,sw⟩,A,B,h,hA,hB,hp,hu,?_⟩
    intro t ht le
    simpa only [returnRead] using bd t ht le

theorem jump_return_iff :
    BoundaryFive.SomeReturn.{w} a.val γ ρ ↔ JumpReturn.{w} a γ ρ := by
  constructor
  · rintro ⟨S,m,P,p,F,r,c,X,u,sol,A,B,h,hA,hB,hp,hu,bd⟩
    rcases sol with ⟨W,e,_⟩ | ⟨j,N,e,sj⟩
    · exact (a.property.2.ne e).elim
    · have eq : a = j := Subtype.ext e
      subst j
      refine ⟨S,m,P,p,F,r,c,N,X,u,sj,A,B,h,hA,hB,hp,hu,?_⟩
      intro t ht le
      simpa only [returnRead] using bd t ht le
  · rintro ⟨S,m,P,p,F,r,c,N,X,u,sj,A,B,h,hA,hB,hp,hu,bd⟩
    refine ⟨S,m,P,p,F,r,c,X,u,Or.inr ⟨a,N,rfl,sj⟩,A,B,h,hA,hB,hp,hu,?_⟩
    intro t ht le
    simpa only [returnRead] using bd t ht le

theorem white_boundary_iff :
    BoundaryFive.BoundaryExponent.{w} 2 γ ρ ↔ WhiteBoundary.{w} γ ρ := by
  constructor
  · intro h μ hm S m P p F r c W X u s t ht
    have b := h hm (Or.inl ⟨W,rfl,s⟩) (t : ℝ) (NNReal.coe_pos.mpr ht)
    simpa only [Real.toNNReal_coe] using local_iff.mp b
  · intro h S m P p F r c μ X u hm sol t ht
    rcases sol with ⟨W,_,sw⟩ | ⟨j,N,e,_⟩
    · exact local_iff.mpr (h μ hm W sw t.toNNReal (Real.toNNReal_pos.mpr ht))
    · exact (j.property.2.ne e.symm).elim

theorem jump_boundary_iff :
    BoundaryFive.BoundaryExponent.{w} a.val γ ρ ↔ JumpBoundary.{w} a γ ρ := by
  constructor
  · intro h μ hm S m P p F r c N X u s t ht
    have b := h hm (Or.inr ⟨a,N,rfl,s⟩) (t : ℝ) (NNReal.coe_pos.mpr ht)
    simpa only [Real.toNNReal_coe] using local_iff.mp b
  · intro h S m P p F r c μ X u hm sol t ht
    rcases sol with ⟨W,e,_⟩ | ⟨j,N,e,sj⟩
    · exact (a.property.2.ne e).elim
    · have eq : a = j := Subtype.ext e
      subst j
      exact local_iff.mpr (h μ hm N sj t.toNNReal (Real.toNNReal_pos.mpr ht))

def Common (α γ ρ : ℝ) : Prop :=
  ρ ∈ Ioo (0:ℝ) (1/2) ∧ BoundaryFive.SomeReturn.{w} α γ ρ ∧
    BoundaryFive.BoundaryExponent.{w} α γ ρ

theorem white_common : Common.{w} 2 γ ρ ↔ WhiteExponent.{w} γ ρ := by
  rw [Common, white_return_iff, white_boundary_iff, WhiteExponent, mem_Ioo, and_assoc]

theorem jump_common : Common.{w} a.val γ ρ ↔ JumpExponent.{w} a γ ρ := by
  rw [Common, jump_return_iff, jump_boundary_iff, JumpExponent, mem_Ioo, and_assoc]

/-- The probed constants are a projection of the very same L15 spectrum. -/
theorem probe_of_spectrum {K : Local17.Physical.Law} {Φ : FM → ℝ}
    (sp : BoundaryFive.Spectrum K k σ Φ) : CriticalGeometry.DF5.ProbeBounds K k σ := by
  obtain ⟨c,C,hc,_,bound⟩ := sp.probe
  exact ⟨c,C,hc,bound⟩

theorem white_spectrum (hg : 1/2 ≤ γ ∧ γ < 1) (e : Common.{w} 2 γ ρ)
    {Φ : FM → ℝ} (sp : BoundaryFive.Spectrum (Shift.whiteKernel.{z} hg) (scaling 2 γ) σ Φ) :
    ρ = σ :=
  white_identification hg (white_common.mp e).2.2.1 (probe_of_spectrum sp)

theorem jump_spectrum (hg : 1/a.val ≤ γ ∧ γ < 1) (e : Common.{w} a.val γ ρ)
    {Φ : FM → ℝ}
    (sp : BoundaryFive.Spectrum (Shift.jumpKernel.{z} (b := a) hg) (scaling a.val γ) σ Φ) :
    ρ = σ :=
  jump_identification hg (jump_common.mp e).2.2.1 (probe_of_spectrum sp)

end SHEUnified.OriginalSeparation
