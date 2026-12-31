import L43.SignedRows

/-! Transfer the inverse resolvent to the original nonnegative clock. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Signed43
open Unified Unified.Stable Unified.Tail Unified.Conv Unified.Couple.Lip
open Unified.Theory10 SHEUnified.R2 Unified.Theory07.Killing
open Unified.DotTakeover.L44
open Unified.Theory11.BandClosure (freeK)
open scoped Unified.Conv
set_option maxHeartbeats 1000000
variable {K : RowK} {d θ θ' : ℝ} {T S : ℝ≥0} {j w g ψ χ : Test}
    {μ : Measure Point} {f : Point → ℝ}
open Unified.Theory11.BandClosure hiding spread
open Unified.Theory11.BandClosure.A2 (Pt Dom liftPoint lift_meas physical endpoint)
variable {O : Option (ℝ × ℝ)} {φ : ℝ → ℝ}

def kernel : Option (ℝ × ℝ) → RowK
  | none => freeK
  | some I => (openInterval I).density Wiener

def expand (ψ : Test) (q : Pt) := ψ (q.1.toNNReal,q.2)

theorem expand_bt (hψ : BTest ψ) : BTest (expand ψ) :=
  bt_comp (y := fun q : Pt => (q.1.toNNReal,q.2)) (by fun_prop) hψ

theorem kernel_pull (O : Option (ℝ × ℝ)) (d : ℝ) (x z : ST) :
    A2.k (physical O) d (liftPoint x) (liftPoint z) = spread (kernel O) d x z := by
  cases O with
  | none =>
    rw [kernel,free_entry]
    simp only [A2.k,physical,Option.map, A2.row,liftPoint,Prod.map,id_eq,x.1.coe_nonneg,
      true_and,NNReal.coe_lt_coe,elapsed,ite_mul,zero_mul]
  | some I =>
    simp only [A2.k,physical,Option.map,A2.row,liftPoint,Prod.map,id_eq,x.1.coe_nonneg,
      true_and,NNReal.coe_lt_coe,kernel,spread,Window.lag,elapsed,ite_mul,zero_mul]

theorem back_pull (O : Option (ℝ × ℝ)) (T : ℝ≥0) (d : ℝ) {e : Pt → ℝ}
    (he : BTest e) (x : ST) :
    A2.back (physical O) d T e (liftPoint x) =
      adj (kernel O) T d (fun z => e (liftPoint z)) x := by
  have hm : Measurable (fun p => A2.k (physical O) d (liftPoint x) p * e p) :=
    ((A2.k_meas _ _).comp measurable_prodMk_left).mul he.1
  have hmap : (box T univ).map liftPoint = A2.strip T := real_time_strip T
  rw [A2.back,← hmap,integral_map lift_meas.aemeasurable hm.aestronglyMeasurable]
  simp only [adj,kernel_pull]

theorem adj_pull (O : Option (ℝ × ℝ)) (T : ℝ≥0) (d : ℝ)
    (hψ : BTest ψ) (x : ST) :
    A2.back (physical O) d T (expand ψ) (liftPoint x) = adj (kernel O) T d ψ x := by
  rw [back_pull _ _ _ (expand_bt hψ)]
  simp only [expand,liftPoint,Prod.map,id_eq,Real.toNNReal_coe]

theorem adj_bt (O : Option (ℝ × ℝ)) (T : ℝ≥0) (hd : 0 ≤ d) (hψ : BTest ψ) :
    BTest (adj (kernel O) T d ψ) := by
  have h := A2.back_bt (physical O) hd T (expand_bt hψ)
  have he : adj (kernel O) T d ψ =
      fun x => A2.back (physical O) d T (expand ψ) (liftPoint x) :=
    funext fun x => (adj_pull O T d hψ x).symm
  rw [he]
  obtain ⟨B,hB⟩ := h.2
  exact ⟨h.1.comp lift_meas,B,fun x => hB _⟩

theorem adj_resolve (O : Option (ℝ × ℝ)) (T : ℝ≥0) (hd : 0 ≤ d) (hψ : BTest ψ) :
    adj (kernel O) T 0 ψ = fun x => adj (kernel O) T d ψ x +
      d * adj (kernel O) T 0 (adj (kernel O) T d ψ) x := by
  funext x
  have h := A2.back_reverse (A2.physical_single O T hd) hd (expand_bt hψ) (liftPoint x)
  rw [adj_pull O T 0 hψ,adj_pull O T d hψ,back_pull O T 0
    (A2.back_bt _ hd _ (expand_bt hψ))] at h
  simpa only [adj_pull O T d hψ] using h

end Unified.Theory11.Signed43
