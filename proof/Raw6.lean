import Bridge6
import Log6
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable (A : Suite)
def raw (α : Unified.Stable.Index) (z : ℝ) (n : Measure ℝ) (t : ℝ) :=
  levy α (relative (mass (P.sharp A.S)) z n t) +
  levy α (relative (pair (P.sharp A.J)) z n t) +
  levy α (relative (single (P.sharp A.W)) z n t) -
  levy α (relative (primitive (P.sharp A.B)) z n t)
theorem rawtests (α : Unified.Stable.Index) (hz : 0 < z) (n : Measure ℝ) [IsFiniteMeasure n] (t : ℝ) :
    StableFormula α (P.sharp A.S) z 1 1 0 (relative (mass (P.sharp A.S)) z n t) ∧
    StableFormula α (P.sharp A.W) z (G n) (g t) 0 (relative (single (P.sharp A.W)) z n t) ∧
    StableFormula α (P.sharp A.J) z (C n) (2*f n t-C n) (C n-2*f n t+1)
      (relative (pair (P.sharp A.J)) z n t) :=
  ⟨(stable_tests α hz (P.sharp2 A.s) (P.logs A.s) n t).1,
    (stable_tests α hz (P.sharp2 A.w) (P.logs A.w) n t).2.1,
    (stable_tests α hz (P.sharp2 A.j) (P.logs A.j) n t).2.2⟩

theorem rel_sum (z : ℝ) (n : Measure ℝ) (t : ℝ) :
    relative (P.test A) z n t = relative (mass (P.sharp A.S)) z n t +
      relative (pair (P.sharp A.J)) z n t + relative (single (P.sharp A.W)) z n t -
      relative (primitive (P.sharp A.B)) z n t := by
  funext x
  simp [relative,test,psi,mass,pair,single,primitive,H,add_div,sub_div]

theorem rel_diff (hz : 0 < z) (n : Measure ℝ) [IsFiniteMeasure n] (t : ℝ) :
    ContDiffOn ℝ 2 (relative (mass (P.sharp A.S)) z n t) (Ici 0) ∧
    ContDiffOn ℝ 2 (relative (pair (P.sharp A.J)) z n t) (Ici 0) ∧
    ContDiffOn ℝ 2 (relative (single (P.sharp A.W)) z n t) (Ici 0) ∧
    ContDiffOn ℝ 2 (relative (primitive (P.sharp A.B)) z n t) (Ici 0) := by
  refine ⟨(mass_profile hz t).regular hz (P.sharp2 A.s),
    (pair_profile hz t).regular hz (P.sharp2 A.j),
    (single_profile hz t).regular hz (P.sharp2 A.w),?_⟩
  have hr : ContDiffOn ℝ 2 (fun x => z*(1+x)) (Ici 0) := by fun_prop
  exact ((P.H2 A.hB).comp hr (fun x hx => mul_pos hz (show 0 < 1+x by linarith [mem_Ici.mp hx]))).div_const z

theorem sumD {i j k l : ℝ → ℝ} {x : ℝ}
    (a : DifferentiableWithinAt ℝ i (Ici 0) x) (b : DifferentiableWithinAt ℝ j (Ici 0) x)
    (c : DifferentiableWithinAt ℝ k (Ici 0) x) (d : DifferentiableWithinAt ℝ l (Ici 0) x) :
    rightD (i+j+k-l) x = rightD i x + rightD j x + rightD k x - rightD l x := by
  rw [rightD,derivWithin_sub ((a.add b).add c) d,derivWithin_add (a.add b) c,derivWithin_add a b]
  rfl
theorem raw_actual (α : Unified.Stable.Index) (hz : 0 < z) (n : Measure ℝ) [IsFiniteMeasure n] (t : ℝ) :
    levy α (relative (P.test A) z n t) = P.raw A α z n t := by
  obtain ⟨s,w,j⟩ := P.rawtests A α hz n t
  have b := (primitive_stable α hz (P.sharp2 A.hB) (P.logs A.hB) n t).1
  obtain ⟨ds,dj,dw,db⟩ := P.rel_diff A hz n t
  have h := sumD (ds.differentiableOn (by simp) 0 self_mem_Ici)
    (dj.differentiableOn (by simp) 0 self_mem_Ici) (dw.differentiableOn (by simp) 0 self_mem_Ici)
    (db.differentiableOn (by simp) 0 self_mem_Ici)
  rw [P.rel_sum]
  unfold raw levy
  rw [← integral_add' s.1 j.1,← integral_add' (s.1.add j.1) w.1,
    ← integral_sub' ((s.1.add j.1).add w.1) b]
  apply integral_congr_ae
  filter_upwards with x
  simp only [compError,Pi.add_apply,Pi.sub_apply,h]
  ring
#print axioms raw_actual
end Gen.Par
