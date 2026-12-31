import Pair6
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable {h x : ℝ} {ρ : ℝ → ℝ}
def rawM (ρ : ℝ → ℝ) (x h : ℝ) (b : ℝ → ℝ) :=
  ∫ y, P.weight h x y * b (P.coordT h x y) ∂ac ρ
def tm (t : ℝ) := t^2
def tg (t : ℝ) := t^2*g t
def pairM (t s : ℝ) := (t^2+s^2)*Unified.Theory08.K t s
def diagM (ρ : ℝ → ℝ) (x h : ℝ) := (∫ y, (P.weight h x y*ρ y)^2) / √(P.c/h)
def allStats (ρ : ℝ → ℝ) (x h z : ℝ) :=
  stats (P.law h x ρ) (P.mu (P.dens h x z ρ)) (P.dens h x z ρ)
def lap1 (ρ : ℝ → ℝ) (x h : ℝ) := (P.rawM ρ x h tm/P.c-P.q1 ρ x h)/h
def lap2 (ρ : ℝ → ℝ) (x h : ℝ) :=
  ((1+P.c)^2*P.rawM ρ x h tg/P.c-(1+P.c)*P.q2 ρ x h)/h
def lap3 (ρ : ℝ → ℝ) (x h : ℝ) :=
  (P.two ρ x h pairM/P.c-2*P.q3 ρ x h+2*P.two ρ x h width+
  2*P.c*(119/100)^2*P.q3 ρ x h-4*P.c*(119/100)*P.diagM ρ x h)/h

structure Differentiation (ρ : ℝ → ℝ) (x h : ℝ) : Prop where
  heat1 : HasDerivAt (P.q1 ρ x)
    (((-P.k-1/2)*P.q1 ρ x h+P.rawM ρ x h tm/(2*P.c))/h) h
  heat2 : HasDerivAt (P.q2 ρ x)
    (((-P.k-1/2)*P.q2 ρ x h+(1+P.c)*P.rawM ρ x h tg/(2*P.c))/h) h
  heat3 : HasDerivAt (P.q3 ρ x)
    (((-2*P.k-1)*P.q3 ρ x h+P.two ρ x h pairM/(2*P.c)+P.two ρ x h width/2)/h) h
  space : ∀ y, HasDerivAt (fun w => P.q1 ρ w h) (P.rawM ρ y h id/√(P.c*h)) y
  space2 : HasDerivAt (deriv (fun w => P.q1 ρ w h)) (P.lap1 ρ x h) x

theorem heat_moments (hh : 0 < h) (hz : 0 < z) (he : P.q1 ρ x h = z) :
    let M := P.allStats ρ x h z
    P.rawM ρ x h tm = z*M.m ∧ P.rawM ρ x h tg = z*M.T ∧
    (P.rawM ρ x h id)^2 = z^2*M.u ∧ P.diagM ρ x h = z^2*M.D := by
  have e := fun b (hb : Measurable (b : ℝ → ℝ)) =>
    moment (P.aw h x) (P.tw h x) (fun y => (P.wp hh x y).le) hz he hb
  exact ⟨e tm (by unfold tm;fun_prop), e tg (by unfold tg g;fun_prop),
    by rw [rawM,e id measurable_id,mul_pow];rfl,P.diag hh hz x ρ⟩
#print axioms heat_moments
end Gen.Par
