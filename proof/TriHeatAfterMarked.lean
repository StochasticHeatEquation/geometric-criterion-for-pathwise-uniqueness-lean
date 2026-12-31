import TriHeatCommon
import TriHeatMarkedLaw
import TriEMRecover

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Stable SHEUnified.Group19
open scoped Range

variable {Q₀ : Measure (Twice P × Space)} [IsProbabilityMeasure Q₀]
    {V₀ : ℕ → Paths.Field (Twice P)} {φ : ℕ → ℕ}


open scoped BoundedContinuousFunction
variable {Y : ℕ → Ω → Space}
    {f₀ : Paths.Field (Twice P)} {A B : Twice P → ArrayR}

variable {Δ : Type*} [n : MeasurableSpace Δ] [StandardBorelSpace Δ]
    {R : Twice P → Δ} {κ : Kernel Ω (Space × Δ)} [IsMarkovKernel κ]


/-- The same marked point process appears in all its records, its counts,
the disintegrated law and the weak equation of the joint increment. -/
def MarkedRecovered {δ : Stable.Index} {D : MarkedPRM δ P F}
    (s : Stable.LocalWeakSolution D γ μ Z u) (ν : FiniteMeasure ℝ) : Prop :=
    ∃ (A B : MarkedPRM δ (twice P) (productF P F)) (V : ℕ → Paths.Field (Twice P)),
      A.N = D.N ∘ Triangle.first P ∧ B.N = D.N ∘ Triangle.second P ∧
      (∀ C, A.count C = D.count C ∘ Triangle.first P) ∧
      (∀ C, B.count C = D.count C ∘ Triangle.second P) ∧ markedPair A B ∧
      Stable.LocalWeakSolution A γ μ (Inclusion.process (Triangle.first P) Z)
        (Inclusion.field (Triangle.first P) u) ∧
      Approx (.marked B) (markedParam s) ν (Inclusion.field (Triangle.first P) u) V ∧
      Paper (.marked B) γ ν (Inclusion.field (Triangle.first P) u) (numbered V) ∧
      Conclusion (twice P) ν V ∧
      ∃ (φ : ℕ → ℕ) (Q : Measure (Twice P × Space)) (_ : IsProbabilityMeasure Q)
        (A' B' : MarkedPRM δ (prob Q) (history Q (productF P F))),
        MarkedLimit A B γ μ (Inclusion.process (Triangle.first P) Z)
          (Inclusion.field (Triangle.first P) u) V Q φ A' B' ∧
        FullLaw (twice P) (Inclusion.field (Triangle.first P) u) V φ Q
          (fun ω => (markedRead A ω,markedRead B ω)) (fun z => (markedRead A' z,markedRead B' z)) ∧
        Layers P F δ.val γ μ Z u Q ∧
        ∃ (κ : Kernel Ω (Space × MarkData)) (_ : IsMarkovKernel κ),
          DriverKernel P F δ.val γ u Q (markedRead D) (markedRead B) (markedRead B') κ ∧
          Stable.LocalWeakSolution A' γ μ (Inclusion.process (lowerSide P Q) Z)
            (Inclusion.field (lowerSide P Q) u) ∧
          ∃ E : MarkedPRM δ (prob Q) (wideF Q F),
            E.N = B'.N ∧ (∀ C, E.count C = B'.count C) ∧
            StableRecord E address (Limit.stable B ∘ old Q) ∧
            DriverKernel P F δ.val γ u Q (markedRead D) (markedRead B) (markedRead E) κ ∧ ∃ Y,
            Paths.WeakData (prob Q) (jointF Q F) δ.val ν Y (difference Q) ∧
            Shift.RandomPaths (prob Q) (jointF Q F) δ.val (fun _ => ν) Y (difference Q) ∧
            Paths.WeakData (prob Q) (wideF Q F) δ.val ν Y (difference Q) ∧
            ∀ f, Gaussian.IsTest f → Stable.LocalIdentity E 1 ν Y
              (Triangle.source δ.val γ (Inclusion.field (lowerSide P Q) u) (difference Q)) f

theorem MarkedComplete.recover {δ : Stable.Index} {D : MarkedPRM δ P F}
    {s : Stable.LocalWeakSolution D γ μ Z u} (l : MarkedComplete s ν) :
    MarkedRecovered s ν := by
  obtain ⟨A,B,V,hA,hB,cA,cB,pair,sl,q,pa,c,φ,Q,hQ,A',B',r,p,layers,_,κ,pk,hk⟩ := l
  have res := marked_rationalResidual sl.paths.predictable q φ
  obtain ⟨_,J,hj,Y,hy,hr,hw,eq⟩ := r.recover_common s sl hB q res
  obtain ⟨E,hE,hC⟩ := r.joint.marked_frozen (r.joint.past (marked_lower sl) q) D
  have he : E.N = B'.N := by rw [hE,r.second,hB]; rfl
  have hi := retain_increase (P:=prob Q) (common_le_wide Q F)
  have ce : ∀ C, E.count C = B'.count C := by
    intro C
    rw [hC,r.count₂,cB]
    rfl
  refine ⟨A,B,V,hA,hB,cA,cB,pair,sl,q,pa,c,φ,Q,hQ,A',B',r,p,layers,κ,pk,hk,r.lower,
    E,he,ce,?_,?_,Y,hy,hr,hw,?_⟩
  · intro i c hc
    obtain ⟨I,hI,hc'⟩ := r.record₂ i c hc
    exact ⟨I,hi.compensated he hI,hc'⟩
  · have ee : markedRead E =ᵐ[prob Q] markedRead B' :=
      marked_read_copy (D:=B') (B:=E) hi he ce
    exact hk.kernel.driver r.joint (markedRead_meas D) (markedRead_meas B) (markedRead_meas E)
      (marked_read_copy (second_retains P F) hB cB)
      (ee.trans (marked_read_copy (retain (productF P F) r.joint.old_law) r.second r.count₂))

  · intro f hf
    have keep := retain_increase (P:=prob Q) (F:=wideF Q F) (J:=wideF Q F) le_rfl
    exact keep.localIdentity (D:=J) (B:=E) (he.trans hj.symm) (eq f hf)

theorem marked_recovered {δ : Stable.Index} {D : MarkedPRM δ P F}
    (s : Stable.LocalWeakSolution D γ μ Z u) (ν : FiniteMeasure ℝ)
    (cmp : ∀ B : MarkedPRM δ (twice P) (productF P F),
      B.N = D.N ∘ Triangle.second P → JumpSign B) :
    MarkedRecovered s ν :=
  (marked_paired_scope s ν cmp).recover


end SHEUnified.TriHeat
end
