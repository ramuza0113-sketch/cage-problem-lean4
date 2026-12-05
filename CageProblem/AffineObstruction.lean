module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Ring.Units
import Mathlib.Tactic.Ring

/-!
# Sharp Universal Girth-14 Metabelian & 1D Affine Barrier Theorem

Every metacyclic semidirect product $\mathbb{Z}_n \rtimes \mathbb{Z}_d$ embeds into the
1-dimensional affine group $\mathrm{AGL}(1, R) = R^\times \ltimes R$ over $R = \mathbb{Z}/n\mathbb{Z}$.
More generally, $\mathrm{AGL}(1, R)$ is **metabelian**: every commutator $[g, h] = g h g^{-1} h^{-1}$
lies in the abelian translation subgroup $\{(1, t) : t \in R\}$, so any two commutators commute:
$$[x, y]\,[x^{-1}, y] = [x^{-1}, y]\,[x, y].$$
Expanding both sides and right-cancelling the common terminal factor $y^{-1}$ yields the
**universal length-7 path collision**
$$x y x^{-1} y^{-1} x^{-1} y x \;=\; x^{-1} y x y^{-1} x y x^{-1},$$
corresponding to a cyclically reduced closed walk of length **14**.

We prove in pure Lean 4:
1. `Affine1D.mul_comm_of_scale_eq_one`: in `Affine1D R` over **any** commutative ring `R`, any two
   pure translations commute.
2. `Affine1D.commutator_scale_eq_one` & `Affine1D.commutators_comm`: every commutator has unit
   scale `1`, so any two commutators in `Affine1D R` commute.
3. `metabelian_length7_collision`: in **any** group `G` in which `[x, y]` and `[x⁻¹, y]` commute,
   `x * y * x⁻¹ * y⁻¹ * x⁻¹ * y * x = x⁻¹ * y * x * y⁻¹ * x * y * x⁻¹`.
4. `affine1D_length7_collision`: unconditional specialization to `Affine1D R` over any `CommRing R`.
-/

@[expose] public section

namespace CageProblem

/-- Elements of the 1D affine group $\mathrm{AGL}(1, R) = R^\times \ltimes R$ over a commutative ring $R$. -/
@[ext]
structure Affine1D (R : Type*) [CommRing R] where
  scale : Rˣ
  trans : R

namespace Affine1D

variable {R : Type*} [CommRing R]

instance : One (Affine1D R) where
  one := ⟨1, 0⟩

instance : Mul (Affine1D R) where
  mul g h := ⟨g.scale * h.scale, (g.scale : R) * h.trans + g.trans⟩

instance : Inv (Affine1D R) where
  inv g := ⟨g.scale⁻¹, -((g.scale⁻¹ : Rˣ) : R) * g.trans⟩

@[simp] lemma one_scale : (1 : Affine1D R).scale = 1 := rfl
@[simp] lemma one_trans : (1 : Affine1D R).trans = 0 := rfl
@[simp] lemma mul_scale (g h : Affine1D R) : (g * h).scale = g.scale * h.scale := rfl
@[simp] lemma mul_trans (g h : Affine1D R) :
    (g * h).trans = (g.scale : R) * h.trans + g.trans := rfl
@[simp] lemma inv_scale (g : Affine1D R) : g⁻¹.scale = g.scale⁻¹ := rfl
@[simp] lemma inv_trans (g : Affine1D R) :
    g⁻¹.trans = -((g.scale⁻¹ : Rˣ) : R) * g.trans := rfl

instance : Group (Affine1D R) where
  mul_assoc a b c := by
    ext
    · simp [mul_assoc]
    · simp only [mul_trans, mul_scale, Units.val_mul]
      ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by
    ext
    · simp
    · simp only [mul_trans, inv_scale, inv_trans, one_trans]
      ring
  div_eq_mul_inv _ _ := rfl

/-- Any two pure translations (`scale = 1`) in `Affine1D R` commute. -/
theorem mul_comm_of_scale_eq_one {u v : Affine1D R} (hu : u.scale = 1) (hv : v.scale = 1) :
    u * v = v * u := by
  ext
  · simp [hu, hv]
  · simp only [mul_trans, hu, hv, Units.val_one]
    ring

/-- Every group commutator `g * h * g⁻¹ * h⁻¹` in `Affine1D R` is a pure translation (`scale = 1`). -/
theorem commutator_scale_eq_one (g h : Affine1D R) :
    (g * h * g⁻¹ * h⁻¹).scale = 1 := by
  simp only [mul_scale, inv_scale]
  calc
    g.scale * h.scale * g.scale⁻¹ * h.scale⁻¹
        = (g.scale * g.scale⁻¹) * (h.scale * h.scale⁻¹) := by
          simp only [mul_assoc, mul_left_comm]
    _ = 1 := by simp

/-- Any two commutators in `Affine1D R` commute (`Affine1D R` is metabelian). -/
theorem commutators_comm (g₁ h₁ g₂ h₂ : Affine1D R) :
    (g₁ * h₁ * g₁⁻¹ * h₁⁻¹) * (g₂ * h₂ * g₂⁻¹ * h₂⁻¹) =
    (g₂ * h₂ * g₂⁻¹ * h₂⁻¹) * (g₁ * h₁ * g₁⁻¹ * h₁⁻¹) :=
  mul_comm_of_scale_eq_one (commutator_scale_eq_one g₁ h₁) (commutator_scale_eq_one g₂ h₂)

end Affine1D

/-- **General Metabelian Length-7 Collision Theorem**:
In any group `G`, if the commutators `x * y * x⁻¹ * y⁻¹` and `x⁻¹ * y * x * y⁻¹` commute, then
the distinct reduced words `x y x⁻¹ y⁻¹ x⁻¹ y x` and `x⁻¹ y x y⁻¹ x y x⁻¹` of length 7 are equal
(yielding a closed reduced walk of length 14). -/
theorem metabelian_length7_collision {G : Type*} [Group G] (x y : G)
    (hcomm : (x * y * x⁻¹ * y⁻¹) * (x⁻¹ * y * x * y⁻¹) =
             (x⁻¹ * y * x * y⁻¹) * (x * y * x⁻¹ * y⁻¹)) :
    x * y * x⁻¹ * y⁻¹ * x⁻¹ * y * x = x⁻¹ * y * x * y⁻¹ * x * y * x⁻¹ := by
  have hmul := congrArg (· * y) hcomm
  simpa [mul_assoc] using hmul

/-- **Corollary (Universal Girth-14 Obstruction in $\mathrm{AGL}(1, R)$)**:
Over every commutative ring $R$, every pair $x, y \in \mathrm{AGL}(1, R)$ satisfies the
length-7 path collision `x y x⁻¹ y⁻¹ x⁻¹ y x = x⁻¹ y x y⁻¹ x y x⁻¹`. -/
theorem affine1D_length7_collision {R : Type*} [CommRing R] (x y : Affine1D R) :
    x * y * x⁻¹ * y⁻¹ * x⁻¹ * y * x = x⁻¹ * y * x * y⁻¹ * x * y * x⁻¹ := by
  have hc : (x * y * x⁻¹ * y⁻¹) * (x⁻¹ * y * x * y⁻¹) =
            (x⁻¹ * y * x * y⁻¹) * (x * y * x⁻¹ * y⁻¹) := by
    simpa using Affine1D.commutators_comm x y x⁻¹ y
  exact metabelian_length7_collision x y hc

end CageProblem
