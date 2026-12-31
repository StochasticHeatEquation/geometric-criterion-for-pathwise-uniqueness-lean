import Charts12
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)

open ProbabilityTheory
namespace Physical
variable {Ω : Type} [MeasurableSpace Ω]
variable (D : PathData Ω) {a : ℝ} (ha : 0 < a) (A : Suite)
    (ρ : ℝ × Ω → ℝ → ℝ)

def valPsi (p : Point Ω) :=
  P.psi A ((win P D ha).now p).z ((win P D ha).now p).n
def valH (p : Point Ω) := P.H A.F ((win P D ha).now p).z
def valTest (i : ℕ) (p : Point Ω) :=
  P.test A ((win P D ha).stopped i p).z ((win P D ha).stopped i p).n
def hPsi (p : Point Ω) :=
  if ((win P D ha).now p).z = 0 then 0 else deriv (P.Psi A (ρ p.1) p.2.1) (atH a p)
def generator (p : Point Ω) :=
  if ((win P D ha).now p).z = 0 then 0 else P.Ls A (ρ p.1) p.2.1 (atH a p)
def xxH (p : Point Ω) :=
  if ((win P D ha).now p).z = 0 then 0 else
    deriv (deriv (fun y => P.H A.F (P.q1 (ρ p.1) y (atH a p)))) p.2.1

abbrev Test := ℝ → ℝ → ℝ → ℝ
def hu (i : ℕ) (σ : ℝ) (φ dh : Test) (p : Point Ω) :=
  ((win P D ha).active i).indicator
    (fun q => lift φ q + atH a q * lift dh q + σ * lift φ q) p * valPsi P D ha A p
def hv (i : ℕ) (σ : ℝ) (φ : Test) (p : Point Ω) :=
  ((win P D ha).active i).indicator (lift φ) p *
    (-atH a p * hPsi P D ha A ρ p + σ * valPsi P D ha A p)
def xu (i : ℕ) (dxx : Test) (p : Point Ω) :=
  ((win P D ha).active i).indicator (fun q => -atH a q/2 * lift dxx q) p * valH P D ha A p
def xv (i : ℕ) (φ : Test) (p : Point Ω) :=
  ((win P D ha).active i).indicator (lift φ) p * (-atH a p/2 * xxH P D ha A ρ p)
def tu (i : ℕ) (ds : Test) (p : Point Ω) :=
  -atH a p * lift ds p * valTest P D ha A i p
def tv (i : ℕ) (φ : Test) (p : Point Ω) :=
  ((win P D ha).active i).indicator (lift φ) p * (atH a p * generator P D ha A ρ p)

-- The stopped test uses the process itself at the stopping time, including singular states.
def rawTest (x h t : ℝ) (o : Ω) :=
  let q := P.stateAt (D.m (t,o)) (posH a h) x (posH_pos ha h)
  P.test A q.z q.n

theorem tu_eq (i : ℕ) (ds : Test) (x h t : ℝ) (o : Ω) :
    tu P D ha A i ds ((t,o),x,h) =
      -posH a h * ds t x h * rawTest P D ha A x h (min t (stop D i o)) o := rfl
theorem tv_eq (i : ℕ) (φ : Test) (x h t : ℝ) (o : Ω) :
    tv P D ha A ρ i φ ((t,o),x,h) =
      (if t < stop D i o then φ t x h else 0) *
      (posH a h * generator P D ha A ρ ((t,o),x,h)) := by
  rw [tv,event]
  rfl
#print axioms tu_eq
#print axioms tv_eq
end Physical
end Gen.Par
