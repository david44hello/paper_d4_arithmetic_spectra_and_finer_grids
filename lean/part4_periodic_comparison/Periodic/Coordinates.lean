-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Periodic.Index
public import Periodic.Retention
public import Periodic.Lift
public import Periodic.Poisson
public import Periodic.Modes

@[expose] public section
noncomputable section
namespace Periodic
open Filter
open scoped Classical Topology RealInnerProductSpace

namespace Cell

variable (X : Cell) (H : AddSubgroup E4)

abbrev Residue := H ⧸ X.K.addSubgroupOf H

def project : H →+ X.Residue H := QuotientAddGroup.mk' _
def repr (g : X.Residue H) : E4 := (g.out : H).val

lemma class_of_repr (g : X.Residue H) : X.project H g.out = g :=
  Quotient.out_eq g

lemma project_eq (x y : H) : X.project H x = X.project H y ↔ x.val - y.val ∈ X.K :=
  QuotientAddGroup.eq_iff_sub_mem

lemma repr_rel (x : H) : X.repr H (X.project H x) - x.val ∈ X.K :=
  (X.project_eq H _ _).mp (X.class_of_repr H _)

lemma proj_repr (g : X.Residue H) (x : H) :
    X.project H x = g ↔ x.val - X.repr H g ∈ X.K := by
  simpa only [repr, X.class_of_repr] using X.project_eq H x g.out

def coordPoint (hk : X.K ≤ H) (p : X.Residue H × Index) : H :=
  ⟨X.repr H p.1 - per X.b p.2, H.sub_mem p.1.out.property (hk (X.per_mem p.2))⟩

lemma coordPoint_project (hk : X.K ≤ H) (g : X.Residue H) (n : Index) :
    X.project H (X.coordPoint H hk (g,n)) = g := by
  apply (X.proj_repr H g _).mpr
  change X.repr H g - per X.b n - X.repr H g ∈ X.K
  rw [sub_right_comm, sub_self, zero_sub]
  exact X.K.neg_mem (X.per_mem n)

theorem coordPoint_bijective (hk : X.K ≤ H) : Function.Bijective (X.coordPoint H hk) := by
  constructor
  · rintro ⟨g,n⟩ ⟨h,m⟩ he
    have hg := congrArg (X.project H) he
    rw [X.coordPoint_project, X.coordPoint_project] at hg
    subst h
    have ht : X.repr H g - per X.b n = X.repr H g - per X.b m :=
      congrArg Subtype.val he
    rw [per_injective X.b (sub_right_inj.mp ht)]
  · intro x
    obtain ⟨n,hn⟩ := (mem_span_iff_per X.b _).mp (X.repr_rel H x)
    refine ⟨(X.project H x,n), Subtype.ext ?_⟩
    change X.repr H (X.project H x) - per X.b n = x.val
    rw [← hn, sub_sub_cancel]

def coords (hk : X.K ≤ H) : (X.Residue H × Index) ≃ H :=
  Equiv.ofBijective _ (X.coordPoint_bijective H hk)

def residueMap (h : X.Residue H) : X.Torus := X.proj (X.repr H h)

lemma residueMap_injective : Function.Injective (X.residueMap H) := by
  intro a b he
  have h := (X.project_eq H a.out b.out).mpr ((X.proj_eq _ _).mp he)
  rwa [X.class_of_repr, X.class_of_repr] at h

lemma mem_residue_range (v : E4) (hv : v ∈ H) : X.proj v ∈ Set.range (X.residueMap H) :=
  ⟨X.project H ⟨v,hv⟩, (X.proj_eq _ _).mpr (X.repr_rel H ⟨v,hv⟩)⟩

lemma residueMap_range : Set.range (X.residueMap H) = (H.map X.proj : Set X.Torus) := by
  ext g
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨X.repr H a,a.out.property,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    exact X.mem_residue_range H _ hv

end Cell

def gridIso (L : Rotation) : rotatedP L ≃+ P where
  toFun x := ⟨L x.val,x.property⟩
  invFun y := ⟨L.symm y.val, by change InP (L (L.symm y.val)); rw [L.apply_symm_apply]; exact y.property⟩
  left_inv x := Subtype.ext (L.symm_apply_apply x.val)
  right_inv y := Subtype.ext (L.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add L x.val y.val)

namespace Cell
variable (X : Cell)

/-- Exact periodization on P/K, including collisions with their multiplicities. -/
theorem periodization (hd : X.Half) : X.Periodization := by
  intro a ha L c T hK hT
  let H := rotatedP L
  have hk : X.K ≤ H := fun v hv => hK v hv
  obtain ⟨hfin,hcard⟩ := X.rotatedP_quotient L hd hk
  let G := X.Residue H
  letI : Finite G := hfin
  letI : Fintype G := Fintype.ofFinite G
  let e : (G × Index) ≃ {v : E4 // InP v} := (X.coords H hk).trans (gridIso L).toEquiv
  have he (g : G) (n : Index) : (e (g,n)).val = L (X.repr H g - per X.b n) := by rfl
  let π : P →+ G := (X.project H).comp (gridIso L).symm.toAddMonoidHom
  have hπ (g : G) (n : Index) : π (e (g,n)) = g := by
    change X.project H ((gridIso L).symm ((gridIso L) (X.coordPoint H hk (g,n)))) = g
    rw [AddEquiv.symm_apply_apply]
    exact X.coordPoint_project H hk g n
  let point (i : Fin X.m) : H := if hi : i ∈ T then ⟨X.rep i-c,hT i hi⟩ else 0
  have hpt (i : Fin X.m) (hi : i ∈ T) : (point i).val = X.rep i - c := by simp [point,hi]
  let q : Fin X.m → G := fun i => X.project H (point i)
  let k : G → ℝ := X.periodizedGaussian a (X.repr H)
  refine ⟨{ G := G, card := ?_, k := k, n := X.retainedCount T q,
            total := X.sum_retainedCount T q, row := X.periodizedGaussian_row e he ha,
            lift := ?_, energy_le := ?_ }⟩
  · rw [← Nat.card_eq_fintype_card]
    exact hcard
  · intro χ
    obtain ⟨ξ,hξ⟩ := exists_character_lift_re π e hπ χ
    exact ⟨ξ, X.periodizedGaussian_lift e he ha χ ξ hξ⟩
  · apply X.retainedCount_energy_le T q k ha
    intro i hi j hj
    apply X.kernel_eq_of_sub_mem
    have h := X.repr_rel H (point i - point j)
    rw [map_sub, AddSubgroup.coe_sub, hpt i hi, hpt j hj, sub_sub_sub_cancel_right] at h
    exact h

end Cell
end Periodic
