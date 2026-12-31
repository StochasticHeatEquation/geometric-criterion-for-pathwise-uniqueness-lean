import QZFromPointwise
import Regular7

/-! Translate the exact density and the second tilted measure occurring
in the L18 pointwise theorem. No density is assigned to an atomic state. -/
noncomputable section
open MeasureTheory Set
namespace Unified.QuantZoom
open Gen.Par (ev ac ac_int regular stats)
open Theory07 (Density avg zeta phiZero gauss potential interaction kernel coupling diag)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {α j k τ t : ℝ} {n : ℝ → ℝ}

theorem regular_dens (hn : regular n) : Dens n := by
  obtain ⟨m,p,prob,sq,second⟩ := hn
  let : IsProbabilityMeasure (ac n) := prob
  have mass : (∫ x, n x) = 1 := by
    simpa using (ac_int m p (fun _ => 1)).symm
  have integ : Integrable n := by
    by_contra bad
    exact zero_ne_one ((integral_undef bad).symm.trans mass)
  refine ⟨⟨ae_of_all _ p,integ,mass,?_⟩,?_⟩
  · simpa only [pow_two] using sq
  simpa only [mul_comm] using second

theorem f_ac (hn : regular n) : Theory08.f (ac n) = potential ℓ n := by
  funext t
  rw [Theory08.f,ac_int hn.1 hn.2.1]
  apply integral_congr_ae
  filter_upwards with y
  exact mul_comm _ _

theorem par_zeta (r : Regime α j k) (n : ℝ → ℝ) :
    r.par.ζ n = zeta phiZero (β j) n := by
  funext t
  simp only [Gen.Par.ζ,zeta,phiZero,one_div,Gen.Par.φ]
  rfl

def shapeStats (j : ℝ) (n : ℝ → ℝ) : Gen.Par.Stats :=
  let z := zeta phiZero (β j) n
  { G := avg n gauss
    C := interaction ℓ n n
    r := avg n z
    H := avg n (fun t => z t * gauss t)
    V := coupling ℓ n z
    U := avg n (fun t => avg n (fun y => ℓ * |t-y| * kernel ℓ t y))
    D := diag n
    m := avg n (fun t => t^2)
    u := (avg n id)^2
    T := avg n (fun t => t^2 * gauss t) }

theorem actual_stats (r : Regime α j k) (hn : regular n) :
    stats (ac n) (r.par.mu n) n = shapeStats j n := by
  let z := zeta phiZero (β j) n
  have m := hn.1
  have p := hn.2.1
  have mz : Measurable (fun t => n t * z t) := by
    unfold z zeta gauss
    fun_prop
  have pz : ∀ t, 0 ≤ n t * z t := by
    intro t
    exact mul_nonneg (p t) (mul_nonneg (Real.rpow_nonneg (Theory07.gauss_bounds t).1.le _)
      (Real.rpow_nonneg (div_nonneg (p t) Theory07.phiZero_pos.le) _))
  have muEq : r.par.mu n = ac (fun t => n t * z t) := by
    rw [Gen.Par.mu,par_zeta]
  have mass : (r.par.mu n).real univ = avg n z := by
    rw [muEq]
    simpa only [integral_const,smul_eq_mul,mul_one,avg] using (ac_int mz pz (fun _ => 1))
  have hH : (∫ t, Theory08.g t ∂r.par.mu n) = avg n (fun t => z t * gauss t) := by
    rw [muEq,ac_int mz pz]
    simp only [avg,mul_assoc]
    rfl
  have hV : (∫ t, Theory08.f (ac n) t ∂r.par.mu n) = coupling ℓ n z := by
    rw [muEq,f_ac hn,ac_int mz pz]
    rfl
  unfold stats
  rw [mass,hH,hV]
  simp only [Theory08.C,Theory08.G,f_ac hn,ac_int m p]
  rfl

theorem par_N0 (B : Polynomial ℝ) (ht : 0 < t) :
    N j k 0 B t = Gen.Par.N (ev B) t := by
  simp only [N,Function.iterate_zero_apply,ite_eq_right ht.ne',shapeL,pow_zero,mul_one,Gen.Par.N,ev]
  ring

theorem par_N1 (B : Polynomial ℝ) (ht : 0 < t) :
    N j k 1 B t = d j k * Gen.Par.N (ev (diffP B)) t := by
  simp only [N,Function.iterate_one,ite_eq_right ht.ne',shapeL,pow_one,Gen.Par.N,ev]
  ring

theorem par_N2 (B : Polynomial ℝ) (ht : 0 < t) :
    N j k 2 B t = d j k^2 * Gen.Par.N (ev (diffP (diffP B))) t := by
  have e : diffP^[2] B = diffP (diffP B) := rfl
  simp only [N,e,ite_eq_right ht.ne',shapeL,Gen.Par.N,ev]
  ring

theorem par_shape (r : Regime α j k) (B : Polys) (hn : regular n) (ht : 0 < t) :
    r.par.shape B.suite (stats (ac n) (r.par.mu n) n) τ t =
      driftForm α j k τ B t n := by
  have eb : B.suite.B + B.suite.F = ev (B.bB+B.bF) := by
    funext y
    change B.bB.eval y + B.bF.eval y = (B.bB+B.bF).eval y
    rw [Polynomial.eval_add]
  rw [actual_stats r hn]
  unfold Gen.Par.shape Gen.Par.drift Gen.Par.action Gen.Par.BG Gen.Par.BC
    Gen.Par.noiseN Gen.Par.noise
  rw [eb]
  simp only [show B.suite.S = ev B.S from rfl, show B.suite.J = ev B.J from rfl,
    show B.suite.W = ev B.P₀ from rfl, show B.suite.F = ev B.bF from rfl,
    show B.suite.B = ev B.bB from rfl,D_eval,par_R r,par_c r,par_d r,
    show r.par.k = k from rfl,show r.par.α = α from rfl,
    show r.par.p = α-1 from rfl,shapeStats,driftForm,stationary,A,
    par_N0 (j:=j) (k:=k) _ ht,par_N1 (j:=j) (k:=k) _ ht,par_N2 (j:=j) (k:=k) _ ht,ℓ]
  ring

theorem r9_shape_sign (r : Regime α j k) (B : Polys) (sg : DriftSign α j k τ B) :
    r.par.ShapeSign B.suite τ := by
  intro n hn v hv
  rw [par_shape r B hn hv.1]
  exact sg v ⟨hv.1.le,hv.2⟩ n (regular_dens hn)

end Unified.QuantZoom
