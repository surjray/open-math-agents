import OMAReductions.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @surjray
/-!
# Erdős 810 via the two-step and three-step return sums

For the quadratic minimizer P put C = tr(P²). We round a cubic
polynomial on vertex weights to prove 7C - 2 tr(P³) ≤ 5α.
The gain over C is two fifths of the return deficit. The proof
uses a weighted neighborhood deletion and a four-root identity.

H1 is proved below. H2 remains open. The reverse implication
keeps the mark set as well as the order and the Latin square.
-/

namespace OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ (X : Type) [DecidableEq X] [Fintype X] (G : X → X → Prop),
    (∀ x y, G x y → G y x) →
    ∃ (p : X → X → ℝ) (I : Finset X),
      (∀ x y, 0 ≤ p x y) ∧ (∀ x y, p x y = p y x) ∧
      (∀ x, ∑ y, p x y = 1) ∧ (∀ x y, p x y ≠ 0 → x = y ∨ G x y) ∧
      (∀ r : X → X → ℝ, (∀ x y, 0 ≤ r x y) → (∀ x y, r x y = r y x) →
        (∀ x, ∑ y, r x y = 1) → (∀ x y, r x y ≠ 0 → x = y ∨ G x y) →
        (∑ x, ∑ y, p x y ^ 2) ≤ (∑ x, ∑ y, r x y ^ 2)) ∧
      (∀ x ∈ I, ∀ y ∈ I, G x y → x = y) ∧
      7*(∑ x, ∑ y, p x y ^ 2) - 2*(∑ x, ∑ y, ∑ z, p x y * p y z * p z x) ≤ 5*(I.card : ℝ)

def H2 : Prop :=
  ∃ K k : ℕ, 0 < K ∧ 0 < k ∧
    ∀ q : ℕ, k ≤ q →
    let n := 2*q
    ∃ (L : Fin n → Fin n → Fin n) (T : Finset (Fin n × Fin n)),
      (∀ i, Function.Injective (L i)) ∧ (∀ j, Function.Injective (fun i => L i j)) ∧
      ∀ p : ↥T → ↥T → ℝ,
        (∀ x y, 0 ≤ p x y) → (∀ x y, p x y = p y x) →
        (∀ x, ∑ y, p x y = 1) →
        (∀ x y, p x y ≠ 0 → x = y ∨
          (L x.val.1 x.val.2 = L y.val.1 y.val.2 ∧
            (x.val.1,y.val.2) ∈ T ∧ (y.val.1,x.val.2) ∈ T)) →
        5*(n : ℝ)^2 ≤ K * (7*(∑ x, ∑ y, p x y ^ 2) -
          2*(∑ x, ∑ y, ∑ z, p x y * p y z * p z x))

theorem cycle2 {X : Type} [Fintype X] (f : X → X → ℝ)
    (h : ∀ v x, f v x + f x v = 0) :
    (∑ v, ∑ x, f v x) = 0 := by
  let S (f : X → X → ℝ) := ∑ v, ∑ x, f v x
  have rot (f : X → X → ℝ) : S f = S (fun v x => f x v) := by
    symm
    unfold S
    rw [sum_comm]
  have p0 := rot f
  have a : S f + S (fun v x => f x v) = 0 := by
    unfold S
    simp only [← sum_add_distrib]
    simp_rw [h]
    simp
  change S f = 0
  linarith only [a,p0]

theorem cycle3 {X : Type} [Fintype X] (f : X → X → X → ℝ)
    (h : ∀ v x y, f v x y + f x y v + f y v x = 0) :
    (∑ v, ∑ x, ∑ y, f v x y) = 0 := by
  let S (f : X → X → X → ℝ) := ∑ v, ∑ x, ∑ y, f v x y
  have rot (f : X → X → X → ℝ) : S f = S (fun v x y => f x y v) := by
    symm
    unfold S
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
  have p0 := rot f
  have p1 := rot (fun v x y => f x y v)
  have a : S f + S (fun v x y => f x y v) + S (fun v x y => f y v x) = 0 := by
    unfold S
    simp only [← sum_add_distrib]
    simp_rw [h]
    simp
  change S f = 0
  linarith only [a,p0,p1]

theorem cycle4 {X : Type} [Fintype X] (f : X → X → X → X → ℝ)
    (h : ∀ v x y z, f v x y z + f x y z v + f y z v x + f z v x y = 0) :
    (∑ v, ∑ x, ∑ y, ∑ z, f v x y z) = 0 := by
  let S (f : X → X → X → X → ℝ) := ∑ v, ∑ x, ∑ y, ∑ z, f v x y z
  have rot (f : X → X → X → X → ℝ) : S f = S (fun v x y z => f x y z v) := by
    symm
    unfold S
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
  have p0 := rot f
  have p1 := rot (fun v x y z => f x y z v)
  have p2 := rot (fun v x y z => f y z v x)
  have a : S f + S (fun v x y z => f x y z v) + S (fun v x y z => f y z v x) + S (fun v x y z => f z v x y) = 0 := by
    unfold S
    simp only [← sum_add_distrib]
    simp_rw [h]
    simp
  change S f = 0
  linarith only [a,p0,p1,p2]

/-- Three nested applications of finite Cauchy–Schwarz bound the weighted
triangle sum. The estimate even holds without the symmetry hypothesis. -/
theorem tri_bound {X : Type} [Fintype X] (B : X → X → ℝ)
    (s : ∀ x y, B x y = B y x) (d : X → ℝ) (pos : ∀ x, 0 ≤ d x) :
    (∑ x, ∑ y, ∑ z, d x * d y * d z * B x y * B x z * B y z)^2 ≤
      (∑ x, ∑ y, d x * d y * (B x y)^2)^3 := by
  clear s
  let e (x y : X) := d x * d y * (B x y)^2
  let a (x : X) := ∑ y, e x y
  let M := ∑ x, a x
  let t (x y z : X) := d x * d y * d z * B x y * B x z * B y z
  have en (x y : X) : 0 ≤ e x y :=
    mul_nonneg (mul_nonneg (pos x) (pos y)) (sq_nonneg _)
  have an (x : X) : 0 ≤ a x := sum_nonneg fun y _ => en x y
  have mn : 0 ≤ M := sum_nonneg fun x _ => an x
  have inner (x y : X) : (∑ z, t x y z)^2 ≤ e x y * (a x * a y) := by
    calc
      _ ≤ (∑ z, e x z) * (∑ z, e x y * e y z) := by
        refine sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset X)
          (r := t x y) (f := e x) (g := fun z => e x y * e y z)
          (fun z _ => en x z) (fun z _ => mul_nonneg (en x y) (en y z)) ?_
        intro z _
        apply le_of_eq
        unfold t e
        ring
      _ = _ := by
        rw [← mul_sum]
        change a x * (e x y * a y) = e x y * (a x * a y)
        ring
  have middle (x : X) : (∑ y, ∑ z, t x y z)^2 ≤ a x * (a x * M) := by
    calc
      _ ≤ (∑ y, e x y) * (∑ y, a x * a y) := by
        exact sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset X)
          (r := fun y => ∑ z, t x y z) (f := e x) (g := fun y => a x * a y)
          (fun y _ => en x y) (fun y _ => mul_nonneg (an x) (an y))
          (fun y _ => inner x y)
      _ = _ := by
        change a x * (∑ y, a x * a y) = a x * (a x * (∑ y, a y))
        rw [← mul_sum]
  calc
    _ ≤ (∑ x, a x) * (∑ x, a x * M) := by
      exact sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset X)
        (r := fun x => ∑ y, ∑ z, t x y z) (f := a) (g := fun x => a x * M)
        (fun x _ => an x) (fun x _ => mul_nonneg (an x) mn)
        (fun x _ => middle x)
    _ = _ := by
      rw [← sum_mul]
      change M * (M * M) = M^3
      ring

set_option maxHeartbeats 1200000 in
/-- The complement triangle bound and a one-sided variation suffice. -/
theorem local_cost (x t R : ℝ) (hx : 0 ≤ x) (ht : t ≤ x^2)
    (sat : 4 ≤ x + 3*t) (hr : R^2 ≤ (x^2 - t)^3) :
    8*x - 2*x^2 + t - 2*x^3 + 2*R ≤ 5 := by
  have h : 1 ≤ x := by
    by_contra! q
    nlinarith only [ht, sat, q, mul_pos (sub_pos.mpr q) (show 0 < x+1 by linarith)]
  let a := (x-1)^2 * (2*x+5)
  let y := x^2 - t
  let Y := x^2 - (4-x)/3
  have ha : 0 ≤ a := mul_nonneg (sq_nonneg _) (by linarith)
  have hy : 0 ≤ y := sub_nonneg.mpr ht
  have hh : y ≤ Y := by unfold y Y; linarith only [sat]
  have endpt : 4*Y^3 ≤ (a+Y)^2 := by
    have cert : (a+Y)^2 - 4*Y^3 =
        (x-1)^2 / 27 * ((108*x+1188/5)*(x-8/5)^2+296*x/25+1343/125) := by
      unfold a Y
      ring
    apply sub_nonneg.mp
    rw [cert]
    positivity
  have b : 2*R ≤ a+y := by
    by_cases z : Y = 0
    · have yy : y = 0 := le_antisymm (hh.trans_eq z) hy
      change R^2 ≤ y^3 at hr
      rw [yy,zero_pow (by decide : (3:ℕ) ≠ 0)] at hr
      have nr : R ≤ 0 := by nlinarith
      linarith
    have pY : 0 < Y := lt_of_le_of_ne (hy.trans hh) (Ne.symm z)
    have cmp : (a+Y)*y ≤ (a+y)*Y := by nlinarith only [mul_le_mul_of_nonneg_left hh ha]
    have e : (2*R*Y)^2 ≤ ((a+Y)*y)^2 := by
      change R^2 ≤ y^3 at hr
      calc
        _ = 4*R^2*Y^2 := by ring
        _ ≤ 4*y^3*Y^2 := by gcongr
        _ = 4*y^2*Y^2*y := by ring
        _ ≤ 4*y^2*Y^2*Y := by gcongr
        _ = 4*Y^3*y^2 := by ring
        _ ≤ (a+Y)^2*y^2 := by gcongr
        _ = _ := by ring
    have w : 2*R*Y ≤ (a+Y)*y := by
      by_contra! u
      have h0 : 0 ≤ (a+Y)*y := by positivity
      nlinarith only [e,mul_pos (sub_pos.mpr u) (show 0 < 2*R*Y + (a+Y)*y by linarith)]
    exact le_of_mul_le_mul_right (w.trans cmp) pY
  unfold a y at b
  linarith only [b]

set_option maxHeartbeats 4000000 in
/-- A triangle touching the fourth vertex and a star with an edge
among its leaves have equal counts after cycling the root. -/
theorem average_loss {X : Type} [Fintype X] (A : X → X → ℝ)
    (sym : ∀ x y, A x y = A y x) (d : X → ℝ) :
    let D (v : X) := ∑ x, d x * A v x
    let t (v : X) := ∑ x, ∑ y, d x * d y * A v x * A v y * A x y
    let R (v : X) := ∑ x, ∑ y, ∑ z, (d x * A v x) * (d y * A v y) * (d z * A v z) *
      (1-A x y) * (1-A x z) * (1-A y z)
    let e (v x : X) := d x * (1 - A v x)
    let F (w : X → ℝ) := 8*(∑ x, w x) - (∑ x, ∑ y, w x * w y * A x y) -
      2*(∑ x, ∑ y, ∑ z, w x * w y * w z * A x y * A x z * A y z)
    (∑ v, d v * (F d - F (e v))) =
      ∑ v, d v * (8*D v - 2*(D v)^2 + t v - 2*(D v)^3 + 2*R v) := by
  intro D t R e F
  let Q (w : X → ℝ) := ∑ x, ∑ y, w x * w y * A x y
  let T (w : X → ℝ) := ∑ x, ∑ y, ∑ z, w x * w y * w z * A x y * A x z * A y z
  have q : (∑ v, d v * (Q d - Q (e v) - (2*(D v)^2 - t v))) = 0 := by
    unfold Q D t e
    simp only [sq, mul_sum, sum_mul, ← sum_sub_distrib]
    apply cycle3
    intro v x y
    rw [sym x v, sym y x, sym y v]
    ring
  have r : (∑ v, d v * (T d - T (e v) - ((D v)^3 - R v))) = 0 := by
    have cube (x : ℝ) : x^3 = x*x*x := by ring
    unfold T D R e
    simp only [cube, mul_sum, sum_mul, ← sum_sub_distrib]
    apply cycle4
    intro v x y z
    rw [sym x v, sym y v, sym z v, sym y x, sym z x, sym z y]
    ring
  have m (v : X) : (∑ x, d x) - (∑ x, e v x) = D v := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by unfold e; ring
  have add :
      (∑ v, d v * (F d - F (e v))) =
      (∑ v, d v * (8*D v - 2*(D v)^2 + t v - 2*(D v)^3 + 2*R v)) -
      (∑ v, d v * (Q d - Q (e v) - (2*(D v)^2 - t v))) -
      2*(∑ v, d v * (T d - T (e v) - ((D v)^3 - R v))) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← m v]
    unfold F Q T
    ring
  rw [add,q,r]
  ring

set_option maxHeartbeats 2500000 in
/-- The exact change when one coordinate is increased by u. -/
theorem variation {X : Type} [DecidableEq X] [Fintype X] (A : X → X → ℝ)
    (sym : ∀ x y, A x y = A y x) (diag : ∀ x, A x x = 1)
    (sqA : ∀ x y, A x y * A x y = A x y) (d : X → ℝ) (v : X) (u : ℝ) :
    let D := ∑ x, d x * A v x
    let t := ∑ x, ∑ y, d x * d y * A v x * A v y * A x y
    let b (x : X) := if x = v then u else 0
    let F (w : X → ℝ) := 8*(∑ x, w x) - (∑ x, ∑ y, w x * w y * A x y) -
      2*(∑ x, ∑ y, ∑ z, w x * w y * w z * A x y * A x z * A y z)
    F (fun x => d x + b x) - F d =
      u * (2*(4 - D - 3*t) - u*(1 + 6*D + 2*u)) := by
  intro D t b F
  let Q (w : X → ℝ) := ∑ x, ∑ y, w x * w y * A x y
  let T (w : X → ℝ) := ∑ x, ∑ y, ∑ z, w x * w y * w z * A x y * A x z * A y z
  let w (x : X) := d x + b x
  have q : Q w - Q d = 2*u*D + u^2 := by
    have a : Q w - Q d =
        ∑ x, ∑ y, b x * (2*d y+b y) * A x y := by
      apply sub_eq_zero.mp
      unfold Q w
      simp only [← sum_sub_distrib]
      apply cycle2
      intro x y
      rw [sym y x]
      ring
    rw [a,sum_eq_single v]
    · have z : (∑ y, b y * A v y) = u := by simp [b,ite_mul,diag]
      have bv : b v = u := by simp [b]
      rw [bv,show (∑ y, u * (2*d y+b y) * A v y) =
          (∑ y, 2*u*(d y*A v y)) + (∑ y, u*(b y*A v y)) from by
            rw [← sum_add_distrib]
            exact sum_congr rfl fun y _ => by ring]
      rw [← mul_sum,← mul_sum,z]
      unfold D
      ring
    · intro x _ ne
      simp [b,ne]
    · simp
  have r : T w - T d = 3*u*t + 3*u^2*D + u^3 := by
    have a : T w - T d =
        ∑ x, ∑ y, ∑ z, b x * (3*d y*d z + 3*b y*d z + b y*b z) *
          A x y * A x z * A y z := by
      apply sub_eq_zero.mp
      unfold T w
      simp only [← sum_sub_distrib]
      apply cycle3
      intro x y z
      rw [sym z x, sym z y, sym y x]
      ring
    have p : (∑ y, ∑ z, 3*u * (d y * d z * A v y * A v z * A y z)) = 3*u*t := by
      unfold t
      simp only [mul_sum]
    have p' : (∑ y, ∑ z, b y * (3*u * d z * A v y * A v z * A y z)) = 3*u^2*D := by
      rw [sum_eq_single v]
      · unfold D
        rw [mul_sum]
        refine sum_congr rfl fun z _ => ?_
        have bv : b v = u := by simp [b]
        rw [bv,diag]
        linear_combination 3*u^2*d z * sqA v z
      · intro y _ ne
        simp [b,ne]
      · simp
    have p'' : (∑ y, ∑ z, b y * b z * u * A v y * A v z * A y z) = u^3 := by
      rw [sum_eq_single v]
      · rw [sum_eq_single v]
        · have bv : b v = u := by simp [b]
          rw [bv,diag]
          ring
        · intro z _ ne
          simp [b,ne]
        · simp
      · intro y _ ne
        simp [b,ne]
      · simp
    rw [a,sum_eq_single v]
    · rw [← p,← p',← p'']
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
      have bv : b v = u := by simp [b]
      rw [bv]
      ring
    · intro x _ ne
      simp [b,ne]
    · simp
  have m : (∑ x, (d x + b x)) = (∑ x, d x) + u := by
    rw [sum_add_distrib]
    simp [b]
  change 8*(∑ x, (d x + b x)) - Q w - 2*T w - (8*(∑ x, d x) - Q d - 2*T d) = _
  rw [m]
  linarith only [q,r]

set_option maxHeartbeats 5000000 in
/-- Round the cubic objective by maximizing in the current box.
On each recursive call the graph is frozen and the box shrinks. -/
theorem cubic_select {X : Type} [DecidableEq X] [Fintype X]
    (A : X → X → ℝ) (sym : ∀ x y, A x y = A y x)
    (diag : ∀ x, A x x = 1) (bit : ∀ x y, A x y = 0 ∨ A x y = 1) :
    let F (w : X → ℝ) := 8*(∑ x, w x) - (∑ x, ∑ y, w x * w y * A x y) -
      2*(∑ x, ∑ y, ∑ z, w x * w y * w z * A x y * A x z * A y z)
    let box (S : Finset X) (x : X) : ℝ := if x ∈ S then 1 else 0
    ∀ S : Finset X, ∀ w : X → ℝ, (∀ x, 0 ≤ w x) → (∀ x, w x ≤ box S x) →
      ∃ I : Finset X, I ⊆ S ∧ (∀ x ∈ I, ∀ y ∈ I, A x y = 1 → x = y) ∧
        F w ≤ 5*(I.card : ℝ) := by
  classical
  intro F box
  have sqA (x y) : A x y * A x y = A x y := by rcases bit x y with h | h <;> simp [h]
  have an (x y) : 0 ≤ A x y := by rcases bit x y with h | h <;> simp [h]
  have cont : Continuous F := by unfold F; fun_prop
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro w lo hi
    obtain ⟨d,hd,opt⟩ :=
      (isCompact_Icc (a := (0 : X → ℝ)) (b := box S)).exists_isMaxOn
        ⟨w,lo,hi⟩ cont.continuousOn
    have dn (x) : 0 ≤ d x := hd.1 x
    have du (x) : d x ≤ box S x := hd.2 x
    have better : F w ≤ F d := opt (show w ∈ Set.Icc (0 : X → ℝ) (box S) from ⟨lo,hi⟩)
    by_cases good : F d ≤ 0
    · refine ⟨∅,empty_subset _,by simp,?_⟩
      simpa using better.trans good
    have exists_pos : ∃ i, 0 < d i := by
      by_contra! h
      have z (x) := le_antisymm (h x) (dn x)
      exact good (by simp [F,z])
    have inside (i : X) (p : 0 < d i) : i ∈ S := by
      by_contra h
      have a := du i
      simp [box,h] at a
      exact (not_lt.mpr a) p
    let D (v : X) := ∑ x, d x * A v x
    let t (v : X) := ∑ x, ∑ y, d x * d y * A v x * A v y * A x y
    let R (v : X) := ∑ x, ∑ y, ∑ z, (d x * A v x) * (d y * A v y) * (d z * A v z) *
      (1-A x y) * (1-A x z) * (1-A y z)
    let e (v x : X) := d x * (1-A v x)
    have bound (v : X) (p : 0 < d v) :
        8*D v - 2*(D v)^2 + t v - 2*(D v)^3 + 2*R v ≤ 5 := by
      have nd : 0 ≤ D v := sum_nonneg fun x _ => mul_nonneg (dn x) (an v x)
      have mass : d v ≤ D v := by
        have h := single_le_sum (f := fun x => d x * A v x)
          (fun x _ => mul_nonneg (dn x) (an v x)) (mem_univ v)
        simpa only [diag,mul_one] using h
      have low : d v ^ 2 ≤ t v := by
        let g (x y) := d x * d y * A v x * A v y * A x y
        have gn (x y) : 0 ≤ g x y :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (dn x) (dn y))
            (an v x)) (an v y)) (an x y)
        have z : g v v ≤ ∑ x, ∑ y, g x y :=
          (single_le_sum (f := g v) (fun y _ => gn v y) (mem_univ v)).trans
            (single_le_sum (f := fun x => ∑ y, g x y)
              (fun x _ => sum_nonneg fun y _ => gn x y) (mem_univ v))
        simpa only [g,diag,mul_one,sq] using z
      have sat : 4 ≤ D v + 3*t v := by
        by_contra! bad
        have gap : 0 < 4 - D v - 3*t v := by linarith only [bad]
        have room : 0 < 1 - d v := by
          by_contra! h
          nlinarith only [low,mass,bad,h,sq_nonneg (d v - 1)]
        let u := min (1 - d v) ((4 - D v - 3*t v)/(3+6*D v))
        have hu : 0 < u := lt_min room (div_pos gap (by positivity))
        have hu1 : u ≤ 1 - d v := min_le_left _ _
        have hu2 : u*(3+6*D v) ≤ 4 - D v - 3*t v :=
          (le_div_iff₀ (by positivity : 0 < 3+6*D v)).mp (min_le_right _ _)
        let b (x : X) := if x = v then u else 0
        have mem : (fun x => d x + b x) ∈ Set.Icc (0 : X → ℝ) (box S) := by
          refine ⟨fun x => ?_,fun x => ?_⟩
          · change 0 ≤ d x + b x
            exact add_nonneg (dn x) (by unfold b; split <;> linarith only [hu])
          · change d x + b x ≤ box S x
            by_cases h : x = v
            · subst x
              simp only [box,inside v p,if_true,b]
              linarith only [hu1]
            · simpa [b,h] using du x
        have der : 0 < 2*(4-D v-3*t v) - u*(1+6*D v+2*u) := by
          have he : 0 ≤ u*(1-u) := mul_nonneg hu.le (by linarith [dn v])
          linarith only [hu2,he,gap]
        have grow : F (fun x => d x + b x) - F d =
            u * (2*(4-D v-3*t v) - u*(1+6*D v+2*u)) :=
          variation A sym diag sqA d v u
        have hg := mul_pos hu der
        rw [← grow] at hg
        exact (not_lt.mpr (opt mem)) (sub_pos.mp hg)
      let B (x y : X) := 1 - A x y
      let c (x : X) := d x * A v x
      have cn (x) : 0 ≤ c x := mul_nonneg (dn x) (an v x)
      have miss : (∑ x, ∑ y, c x * c y * (B x y)^2) = (D v)^2 - t v := by
        unfold D t
        simp only [sq, mul_sum, sum_mul, ← sum_sub_distrib]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        unfold c B
        rcases bit x y with h|h <;> rw [h] <;> ring
      refine local_cost _ _ _ nd ?_ sat ?_
      · apply sub_nonneg.mp
        rw [← miss]
        exact sum_nonneg fun x _ => sum_nonneg fun y _ =>
          mul_nonneg (mul_nonneg (cn x) (cn y)) (sq_nonneg _)
      · have tr := tri_bound B (fun x y => by unfold B; rw [sym x y]) c cn
        rw [miss] at tr
        exact tr
    have pick : ∃ v, 0 < d v ∧ F d - F (e v) ≤ 5 := by
      by_contra! fail
      have avg : (∑ v, d v * (F d - F (e v))) =
          ∑ v, d v * (8*D v - 2*(D v)^2 + t v - 2*(D v)^3 + 2*R v) :=
        average_loss A sym d
      have lhs : (∑ v, d v * 5) < ∑ v, d v * (F d - F (e v)) := by
        refine sum_lt_sum (fun v _ => ?_) ?_
        · rcases (dn v).eq_or_lt with z|h
          · simp [← z]
          exact (mul_lt_mul_of_pos_left (fail v h) h).le
        obtain ⟨i,hi⟩ := exists_pos
        exact ⟨i,mem_univ _,mul_lt_mul_of_pos_left (fail i hi) hi⟩
      rw [avg] at lhs
      apply (not_le.mpr lhs)
      refine sum_le_sum fun v _ => ?_
      rcases (dn v).eq_or_lt with z|h
      · simp [← z]
      exact mul_le_mul_of_nonneg_left (bound v h) h.le
    obtain ⟨v,p,pay⟩ := pick
    let B := S.filter fun x => A v x = 1
    have sub : B ⊆ S := filter_subset _ _
    have hv := inside v p
    have vb : v ∈ B := mem_filter.mpr ⟨hv,diag v⟩
    have lt : S \ B ⊂ S := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hv)).2 vb⟩
    have l (x) : 0 ≤ e v x := by
      rcases bit v x with a|a <;> simp [e,a,dn]
    have u (x) : e v x ≤ box (S \ B) x := by
      have q := du x
      rcases bit v x with a|a
      · simpa [box,e,B,a] using q
      · have nn : 0 ≤ box (S \ B) x := by unfold box; split <;> norm_num
        rw [show e v x = 0 by simp [e,a]]
        exact nn
    obtain ⟨I,si,free,small⟩ := ih _ lt (e v) l u
    have no (x) (hx : x ∈ I) : A v x ≠ 1 := fun h =>
      (mem_sdiff.mp (si hx)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (si hx)).1,h⟩)
    have nv : v ∉ I := fun h => no v h (diag v)
    refine ⟨insert v I,insert_subset hv (Subset.trans si sdiff_subset),?_,?_⟩
    · intro x hx y hy edge
      rcases mem_insert.mp hx with rfl | a <;> rcases mem_insert.mp hy with rfl | b
      · rfl
      · exact (no _ b edge).elim
      · exact (no _ a ((sym _ _).trans edge)).elim
      · exact free _ a _ b edge
    rw [card_insert_of_notMem nv,Nat.cast_add,Nat.cast_one]
    linarith only [better,pay,small]

set_option maxHeartbeats 5000000 in
/-- Reuse the first variations of the quadratic walk in the parent,
then round its diagonal by the cubic inequality. -/
theorem cubic_walk : H1 := by
  intro X _ _ G sym
  let Walk (G : X → X → Prop) (p : X → X → ℝ) : Prop :=
    (∀ x y, 0 ≤ p x y) ∧ (∀ x y, p x y = p y x) ∧
    (∀ x, ∑ y, p x y = 1) ∧ (∀ x y, p x y ≠ 0 → x = y ∨ G x y)

  let cost (p : X → X → ℝ) : ℝ := ∑ x, ∑ y, p x y ^ 2

  let stay (x y : X) : ℝ := if x = y then 1 else 0

  have still : Walk G stay := by
    refine ⟨fun x y => ?_,fun x y => ?_,fun x => ?_,fun x y h => ?_⟩
    · unfold stay
      split <;> norm_num
    · simp [stay,eq_comm]
    · simp [stay]
    · exact Or.inl (by by_contra a; simp [stay,a] at h)

  have optimize :
      ∃ p, Walk G p ∧ ∀ r, Walk G r → cost p ≤ cost r := by
    let S : Set (X → X → ℝ) := {p | Walk G p}
    have closed : IsClosed S := by
      have ev (x y : X) : Continuous (fun p : X → X → ℝ => p x y) := by fun_prop
      have repr : S = {p : X → X → ℝ | ∀ x y, 0 ≤ p x y} ∩
        ({p | ∀ x y, p x y = p y x} ∩ ({p | ∀ x, ∑ y, p x y = 1} ∩
        {p | ∀ x y, ∀ _ : ¬(x = y ∨ G x y), p x y = 0})) := by
        ext p
        simp only [S, Walk, Set.mem_ofPred_eq, Set.mem_inter_iff]
        exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
          forall_congr' fun x => forall_congr' fun y => by tauto
      have allClosed {I : Type} {P : (X → X → ℝ) → I → Prop}
          (h : ∀ i, IsClosed {p | P p i}) : IsClosed {p | ∀ i, P p i} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter h
      rw [repr]
      refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
      · exact allClosed fun x => allClosed fun y =>
          isClosed_le continuous_const (ev x y)
      · exact allClosed fun x => allClosed fun y =>
          isClosed_eq (ev x y) (ev y x)
      · exact allClosed fun x => isClosed_eq (by fun_prop) continuous_const
      · exact allClosed fun x => allClosed fun y =>
          by
            by_cases h : x = y ∨ G x y
            · simp [h]
            · simpa [h] using (isClosed_eq (ev x y) (continuous_const (y := (0:ℝ))))
    have compact : IsCompact S := by
      refine (isCompact_Icc (a := (0 : X → X → ℝ)) (b := 1)).of_isClosed_subset closed ?_
      intro p hp
      change Walk G p at hp
      refine ⟨hp.1,fun x y => ?_⟩
      change p x y ≤ 1
      exact (single_le_sum (f := p x) (fun z _ => hp.1 x z) (mem_univ y)).trans_eq (hp.2.2.1 x)
    obtain ⟨p,hp,low⟩ := compact.exists_isMinOn ⟨stay,still⟩
      (show Continuous (cost) from by unfold cost; fun_prop).continuousOn
    exact ⟨p,hp,fun r hr => low hr⟩

  have direction {p : X → X → ℝ}
      (low : ∀ r, Walk G r → cost p ≤ cost r) (d : X → X → ℝ)
      (a : ℝ) (ha : 0 < a)
      (ok : ∀ t : ℝ, 0 < t → t ≤ a → Walk G (fun i j => p i j + t * d i j)) :
      0 ≤ ∑ i, ∑ j, p i j * d i j := by
    let b := ∑ i, ∑ j, p i j * d i j
    change 0 ≤ b
    by_contra! hb
    have hn : 0 ≤ cost d := sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
    let t := min a (-b / (cost d + 1))
    have ht : 0 < t := lt_min ha (div_pos (by linarith) (by linarith))
    have small : t * (cost d + 1) ≤ -b :=
      (le_div_iff₀ (by linarith : 0 < cost d + 1)).mp (min_le_right _ _)
    have cmp := low _ (ok t ht (min_le_left _ _))
    have eq : cost (fun i j => p i j + t * d i j) = cost p + 2*t*b + t^2*cost d := by
      unfold cost b
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [eq] at cmp
    have h : 2*b + t * cost d < 0 := by linarith
    linarith only [cmp,mul_neg_of_pos_of_neg ht h]

  obtain ⟨p,hp,low⟩ := optimize
  have trace_bound : cost p ≤ ∑ x, p x x := by
    have ok (t : ℝ) (ht : 0 < t) (le : t ≤ 1) :
        Walk G (fun i j => p i j + t * (stay i j - p i j)) := by
      have hs := still
      refine ⟨fun i j => ?_,fun i j => ?_,fun i => ?_,fun i j nz => ?_⟩
      · nlinarith only [mul_nonneg (sub_nonneg.mpr le) (hp.1 i j),
          mul_nonneg ht.le (hs.1 i j)]
      · simp only [hp.2.1 i j,hs.2.1 i j]
      · rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hp.2.2.1 i, hs.2.2.1 i]
        ring
      · by_contra bad
        have a := not_ne_iff.mp (mt (hp.2.2.2 i j) bad)
        have b := not_ne_iff.mp (mt (hs.2.2.2 i j) bad)
        simp [a,b] at nz
    have h := direction low (fun i j => stay i j - p i j) 1 one_pos ok
    simp only [mul_sub, sum_sub_distrib, stay, mul_ite, mul_zero, mul_one, sum_ite_eq,
      mem_univ, if_true, ← sq] at h
    exact sub_nonneg.mp h

  have balance (x y : X) (xy : G x y) (px : 0 < p x x) (py : 0 < p y y) :
      p x x + p y y ≤ 2*p x y := by
    by_cases same : x = y
    · subst y
      linarith
    let v (i : X) : ℝ := stay x i - stay y i
    let d (i j : X) := -(v i * v j)
    have van (i : X) (a : i ≠ x) (b : i ≠ y) : v i = 0 := by
      simp [v,stay,a.symm,b.symm]
    have vx : v x = 1 := by simp [v,stay,Ne.symm same]
    have vy : v y = -1 := by simp [v,stay,same]
    have vs : ∑ j, v j = 0 := by simp [v,stay,sum_sub_distrib]
    have ok (t : ℝ) (ht : 0 < t) (h : t ≤ min (p x x) (p y y)) :
        Walk G (fun i j => p i j + t * d i j) := by
      obtain ⟨tx,ty⟩ := le_min_iff.mp h
      refine ⟨fun i j => ?_,fun i j => ?_,fun i => ?_,fun i j nz => ?_⟩
      · by_cases a : i = x ∨ i = y
        · by_cases b : j = x ∨ j = y
          · have h0 := hp.1 i j
            rcases a with a|a <;> rcases b with b|b <;> rw [a,b] at h0 ⊢ <;>
              simp only [d,vx,vy] <;> linarith
          · simp [d,van j (not_or.mp b).1 (not_or.mp b).2,hp.1]
        · simp [d,van i (not_or.mp a).1 (not_or.mp a).2,hp.1]
      · unfold d
        simp only [hp.2.1 i j, mul_comm (v i) (v j)]
      · simp only [sum_add_distrib,← mul_sum,hp.2.2.1,d,sum_neg_distrib,vs,mul_zero,neg_zero,add_zero]
      · by_cases a : i = x ∨ i = y
        · by_cases b : j = x ∨ j = y
          · rcases a with a|a <;> rcases b with b|b <;> rw [a,b] <;> simp [xy,sym x y xy]
          · apply hp.2.2.2 i j
            simpa [d,van j (not_or.mp b).1 (not_or.mp b).2] using nz
        · apply hp.2.2.2 i j
          simpa [d,van i (not_or.mp a).1 (not_or.mp a).2] using nz
    have test (f : X → ℝ) : ∑ j, f j * v j = f x - f y := by
      simp [v,stay,mul_sub,sum_sub_distrib]
    have h := direction low d _ (lt_min px py) ok
    have eq (i : X) : ∑ j, p i j * d i j = (p i y - p i x) * v i := by
      calc
        _ = -v i * ∑ j, p i j * v j := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by unfold d; ring
        _ = _ := by rw [test]; ring
    simp_rw [eq] at h
    rw [test (fun i => p i y - p i x),hp.2.1 y x] at h
    linarith

classical
  let A (x y : X) : ℝ := if x = y ∨ G x y then 1 else 0
  have ak (x y) : A x y = 1 ↔ x = y ∨ G x y := by
    by_cases h : x = y ∨ G x y <;> simp [A,h]
  have abit (x y) : A x y = 0 ∨ A x y = 1 := by
    by_cases h : x = y ∨ G x y <;> simp [A,h]
  have asy (x y) : A x y = A y x := by
    have h : (x = y ∨ G x y) ↔ (y = x ∨ G y x) :=
      or_congr eq_comm ⟨sym x y,sym y x⟩
    simp only [A,h]
  have ad (x) : A x x = 1 := (ak x x).mpr (Or.inl rfl)
  let d (x : X) := p x x
  have dn (x : X) : 0 ≤ d x := hp.1 x x
  have du (x : X) : d x ≤ 1 :=
    (single_le_sum (f := p x) (fun y _ => hp.1 x y) (mem_univ x)).trans_eq (hp.2.2.1 x)
  obtain ⟨I,_,free,rounding⟩ :=
    cubic_select A asy ad abit univ d dn (fun x => by simpa using du x)
  have pair (x y : X) : d x * d y * A x y ≤ (p x y)^2 := by
    rcases abit x y with zero | one
    · rw [zero,mul_zero]
      exact sq_nonneg _
    rw [one,mul_one]
    rcases (ak x y).mp one with rfl | edge
    · change d x * d x ≤ d x ^ 2
      rw [sq]
    rcases (dn x).eq_or_lt with hx | hx
    · rw [← hx,zero_mul]
      exact sq_nonneg _
    rcases (dn y).eq_or_lt with hy | hy
    · rw [← hy,mul_zero]
      exact sq_nonneg _
    have b : d x + d y ≤ 2*p x y := balance x y edge hx hy
    have c : (d x + d y)^2 ≤ (2*p x y)^2 := by
      exact pow_le_pow_left₀ (add_nonneg (dn x) (dn y)) b 2
    nlinarith only [c,sq_nonneg (d x - d y)]
  have tri (x y z : X) :
      d x * d y * d z * A x y * A x z * A y z ≤ p x y * p y z * p z x := by
    have an (i j) : 0 ≤ A i j := by rcases abit i j with k|k <;> simp [k]
    have ae (i j) : A i j ^ 2 = A i j := by rcases abit i j with k|k <;> simp [k]
    have n (i j) : 0 ≤ d i * d j * A i j := mul_nonneg (mul_nonneg (dn i) (dn j)) (an i j)
    have l : (d x * d y * d z * A x y * A x z * A y z)^2 ≤ (p x y * p y z * p z x)^2 := by
      calc
        _ = d x ^ 2 * d y ^ 2 * d z ^ 2 * A x y ^ 2 * A x z ^ 2 * A y z ^ 2 := by ring
        _ = (d x*d y*A x y)*(d y*d z*A y z)*(d z*d x*A z x) := by
          rw [ae,ae,ae,asy z x]
          ring
        _ ≤ (p x y)^2*(p y z)^2*(p z x)^2 :=
          mul_le_mul (mul_le_mul (pair x y) (pair y z) (n y z) (sq_nonneg _))
            (pair z x) (n z x) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = _ := by ring
    have right : 0 ≤ p x y * p y z * p z x :=
      mul_nonneg (mul_nonneg (hp.1 x y) (hp.1 y z)) (hp.1 z x)
    by_contra! bad
    have pos : 0 < d x * d y * d z * A x y * A x z * A y z + p x y * p y z * p z x :=
      add_pos_of_pos_of_nonneg (lt_of_le_of_lt right bad) right
    nlinarith only [l,mul_pos (sub_pos.mpr bad) pos]
  have q : (∑ x, ∑ y, d x * d y * A x y) ≤ cost p :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => pair x y
  have t : (∑ x, ∑ y, ∑ z, d x * d y * d z * A x y * A x z * A y z) ≤
      ∑ x, ∑ y, ∑ z, p x y * p y z * p z x :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => tri x y z
  refine ⟨p,I,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,?_,?_,?_⟩
  · intro r rn rs rr ra
    exact low r ⟨rn,rs,rr,ra⟩
  · exact fun x hx y hy h => free x hx y hy ((ak x y).mpr (Or.inr h))
  · change cost p ≤ ∑ x, d x at trace_bound
    change 7*cost p - 2*(∑ x, ∑ y, ∑ z, p x y * p y z * p z x) ≤ 5*(I.card : ℝ)
    linarith only [trace_bound,rounding,q,t]

/-- Every feasible walk has cubic trace at most its collision cost. -/
theorem trace_three {X : Type} [Fintype X] (p : X → X → ℝ)
    (nn : ∀ x y, 0 ≤ p x y) (sym : ∀ x y, p x y = p y x)
    (row : ∀ x, ∑ y, p x y = 1) :
    (∑ x, ∑ y, ∑ z, p x y * p y z * p z x) ≤ ∑ x, ∑ y, p x y ^ 2 := by
  let d (x) := ∑ z, p x z ^ 2
  have col (y) : ∑ x, p x y = 1 := by
    calc
      _ = ∑ x, p y x := sum_congr rfl fun x _ => sym x y
      _ = _ := row y
  have mass : (∑ x, ∑ y, p x y * (d y + d x)) = 2*(∑ x, d x) := by
    simp only [mul_add,sum_add_distrib]
    have swap : (∑ x, ∑ y, p x y * d y) = ∑ y, ∑ x, p x y * d y := sum_comm
    rw [swap]
    simp only [← sum_mul,col,row,one_mul]
    ring
  have bd : 2*(∑ x, ∑ y, ∑ z, p x y * p y z * p z x) ≤
      ∑ x, ∑ y, p x y * (d y + d x) := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    unfold d
    rw [← sum_add_distrib,mul_sum,mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [sym z x]
    nlinarith only [mul_nonneg (nn x y) (sq_nonneg (p y z - p x z))]
  rw [mass] at bd
  exact le_of_mul_le_mul_left bd (by norm_num : (0:ℝ) < 2)

/-- Restrict to the independent set. The input and output thresholds
use the same constant and the same Latin square. -/
theorem main : H1 → H2 → OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro take ⟨K,k,hK,hk,boards⟩
  refine ⟨K,k,hK,hk,?_⟩
  intro q hq
  let n := 2*q
  obtain ⟨L,T,lr,lc,test⟩ := boards q hq
  let G (x y : ↥T) := L x.val.1 x.val.2 = L y.val.1 y.val.2 ∧
    (x.val.1,y.val.2) ∈ T ∧ (y.val.1,x.val.2) ∈ T
  obtain ⟨p,I,nn,sym,row,supp,_,ind,small⟩ :=
    take ↥T G (fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩)
  have big := (test p nn sym row supp).trans
    (mul_le_mul_of_nonneg_left small (by positivity : (0:ℝ) ≤ K))
  let U := I.image Subtype.val
  have eq : U.card = I.card := card_image_of_injective _ Subtype.val_injective
  have sub : U ⊆ T := by
    intro z hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    exact a.property
  refine ⟨L,U,lr,lc,?_⟩
  intro r _ _ rows allowed
  have diag (x y : ↥U) (nz : r x y ≠ 0) : x = y := by
    rcases allowed x y nz with same | h
    · exact same
    · apply Subtype.ext
      have aux (e) (he : e ∈ U) (f) (hf : f ∈ U)
          (g : L e.1 e.2 = L f.1 f.2) (a : (e.1,f.2) ∈ U) (b : (f.1,e.2) ∈ U) :
          e = f := by
        obtain ⟨i,hi,rfl⟩ := mem_image.mp he
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
        exact congrArg Subtype.val (ind i hi j hj ⟨g,sub a,sub b⟩)
      exact aux _ x.property _ y.property h.1 h.2.1 h.2.2
  rw [OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.rigid r rows diag,Fintype.card_coe,eq]
  linarith only [big]

/-- The reverse implication works on the very same mask. -/
theorem converse : OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 → H2 := by
  rintro ⟨K,k,hK,hk,boards⟩
  refine ⟨K,k,hK,hk,?_⟩
  intro q hq
  obtain ⟨L,T,lr,lc,test⟩ := boards q hq
  refine ⟨L,T,lr,lc,?_⟩
  intro p nn sym row allowed
  have b := test p nn sym row allowed
  have c := mul_le_mul_of_nonneg_left (trace_three p nn sym row) (by positivity : (0:ℝ) ≤ K)
  linarith only [b,c]

end OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
