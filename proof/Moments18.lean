import Regular7
import Shape8

open MeasureTheory Set Filter
open Unified.Theory07 Unified.Theory07.Grid SHEUnified.Group24
open Gen Gen.Par
noncomputable section
namespace L18Finite
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable (P : Gen.Par) {n : ℝ → ℝ}

theorem density (h : regular n) :
    Density n ∧ Integrable (fun t => n t * t^2) := by
  obtain ⟨hm,hp,hi,h₂,hm₂⟩ := h
  have : IsProbabilityMeasure (ac n) := hi
  have h1 : (∫ t, n t) = 1 := by
    simpa using (ac_int hm hp (fun _ => 1)).symm
  exact ⟨⟨Eventually.of_forall hp,by
    by_contra hn
    exact one_ne_zero (h1.symm.trans (integral_undef hn)),
    h1,by simpa only [pow_two] using h₂⟩,by simpa only [mul_comm] using hm₂⟩

theorem potential_eq (hm : Measurable n) (hp : ∀ x, 0 ≤ n x) :
    Unified.Theory08.f (ac n) = potential (119/100) n := by
  funext x
  unfold Unified.Theory08.f potential
  rw [ac_int hm hp]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => mul_comm (n y) (Unified.Theory08.K x y)

theorem zeta_eq (n : ℝ → ℝ) :
    P.ζ n = zeta phiZero P.β n := by
  unfold Gen.Par.ζ zeta phiZero Gen.Par.φ
  rw [one_div]
  rfl

def fromY (n : ℝ → ℝ) (β : ℝ) : Stats :=
  let y := R7Support.vec n β
  ⟨y 9,y 6,y 1,y 12,y 8,y 14,y 5,Unified.Theory07.avg n (fun t => t^2),y 4,y 11⟩

theorem real_stats (hm : Measurable n) (hp : ∀ x, 0 ≤ n x) :
    stats (ac n) (P.mu n) n = fromY n P.β := by
  have hv : (P.mu n).real univ = Unified.Theory07.avg n (zeta phiZero P.β n) := by
    have h := (P.mu_int hm hp (fun _ => 1)).symm
    rw [integral_const,smul_eq_mul,mul_one,zeta_eq] at h
    simpa only [mul_one,Unified.Theory07.avg] using h
  have hc : Unified.Theory08.C (ac n) = interaction (119/100) n n := by
    rw [Unified.Theory08.C,potential_eq hm hp,ac_int hm hp]; rfl
  have hg : Unified.Theory08.G (ac n) = Unified.Theory07.avg n gauss := by
    rw [Unified.Theory08.G,ac_int hm hp]; rfl
  have hh : (∫ t, Unified.Theory08.g t ∂P.mu n) =
      Unified.Theory07.avg n (fun t => zeta phiZero P.β n t * gauss t) := by
    rw [← P.mu_int hm hp,zeta_eq]
    simp only [mul_assoc,Unified.Theory07.avg]; rfl
  have hf : (∫ t, Unified.Theory08.f (ac n) t ∂P.mu n) =
      coupling (119/100) n (zeta phiZero P.β n) := by
    rw [← P.mu_int hm hp,potential_eq hm hp,zeta_eq]; rfl
  have hu : (∫ t, ∫ s, (119/100)*|t-s| * Unified.Theory08.K t s ∂ac n ∂ac n) =
      pairDistance n := by
    simp_rw [ac_int hm hp]; rfl
  unfold stats
  rw [hg,hc,hv,hh,hf,hu,ac_int hm hp,ac_int hm hp,ac_int hm hp]
  rfl

theorem transform_eq (f : ℝ → ℝ) :
    L29Shape.transform P.x₀ P.β f = P.RB f := by
  funext v
  unfold L29Shape.transform L29Dual.R Gen.Par.RB CertSign.R
  rw [P.kernel]

#print axioms density
#print axioms real_stats
#print axioms transform_eq
end L18Finite
