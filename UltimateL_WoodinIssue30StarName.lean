import UltimateL_WoodinIssue30RestrictAction
/-!
# A canonical name for the ordinary symmetric reals

Collect the genuine names for all reals at the cardinal cuts. The
order graph is required to contain pairs only, so the collected name
at each cut is unique even if the original order used junk entries.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66.Symmetric
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable {w δ K P R F i j x y p q a b d c κ A B S : M.Domain}

variable {o r s : M.Domain}

set_predicate Piece / piece_m (w o κ r) in M using k,I,Z.1 :=
  ⟪∃ A B S, Standard(w,κ,A,B,S) ∧
    (∀ v ∈ S, ∃ p q, kpair0_sat_l(v,p,q)) ∧ Rn_d(B,S,o,w,r)⟫

set_predicate StarName / starName_m (w o δ P r) in M using Z,I,Z.1 :=
  ⟪name_sat_l(P,r) ∧ ∀ v, v ∈ r ↔
    ∃ κ ∈ δ, Formula.satisfies_isCardinal_iff(κ) ∧ ∃ s, Piece(w,o,κ,s) ∧ v ∈ s⟫

theorem piece_exists (hw : M.IsOmega w) (empty : ∀ x, ¬ M.mem x o) (κ : M.Domain) :
    ∃ r, Piece Z w o κ r := by
  obtain ⟨A,B,_,L⟩ := levy_exists Z w κ
  obtainₛ S,rel,edge := ⟪p,q ∈ B | q ⊆ p⟫ using I
  have low : Levy Z w κ A B S := ⟨L.positions,L.conditions,edge⟩
  obtain ⟨r,h⟩ := rn_exists_l Z (R:=S) (ω:=w) (empty_mem Z low hw empty)
  exact ⟨r,A,B,S,(as_standard Z).mpr low,rel.1,h⟩

theorem piece_unique (h : Piece Z w o κ r) (g : Piece Z w o κ s) : r = s := by
  obtain ⟨A,B,S,lo,srel,rn⟩ := h
  obtain ⟨A',B',S',lo',srel',rn'⟩ := g
  obtain ⟨rfl,rfl⟩ := lo.unique lo'
  obtain rfl := entry_ext_l M Z.1 srel srel'
    (fun a b => (lo.2.2 a b).trans (lo'.2.2 a b).symm)
  exact Rn_d.unique_l I Z rn rn'

theorem name_exists (L : Levy Z w δ K P R) (hw : M.IsOmega w)
    (empty : ∀ x, ¬ M.mem x o) (od : M.IsOrdinal δ) :
    ∃ r, StarName Z w o δ P r := by
  obtainₛ C,low := ⟪κ ∈ δ | Formula.satisfies_isCardinal_iff(κ)⟫ using I
  have total a (_ : M.mem a C) := piece_exists Z hw empty a
  have once a (_ : M.mem a C) x y (h : Piece Z w o a x) (g : Piece Z w o a y) :=
    piece_unique Z h g
  letₛ (via [total,once]) D := ⟪κ ∈ C ↦ s | Piece(w,o,κ,s)⟫ using I
  obtainₛ r,un := ⟪⋃D⟫
  have read v : M.mem v r ↔ ∃ κ, M.mem κ δ ∧ M.IsCardinal I κ ∧
      ∃ s, Piece Z w o κ s ∧ M.mem v s := by
    constructor
    · intro h
      obtain ⟨s,sd,vs⟩ := (un v).mp h
      obtain ⟨κ,kc,p⟩ := (hD s).mp sd
      exact ⟨κ,((low _).mp kc).1,((low _).mp kc).2,s,p,vs⟩
    · rintro ⟨κ,kd,ck,s,p,vs⟩
      exact (un v).mpr ⟨s,(hD s).mpr ⟨κ,(low κ).mpr ⟨kd,ck⟩,p⟩,vs⟩
  refine ⟨r,?_,read⟩
  apply (name_unfold_l M (name_ops_l M Z) P r).mpr
  intro v h
  obtain ⟨κ,kd,_,s,⟨_,B,_,st,_,_,_,_,rn⟩,vs⟩ := (read v).mp h
  have sub := st.subset ((as_standard Z).mpr L) (od.transitive _ kd)
  obtain ⟨a,p,pair,hp,na⟩ := (name_unfold_l M (name_ops_l M Z) B s).mp rn.name v vs
  exact ⟨a,p,pair,sub p hp,name_conditions_mono_l sub na⟩

theorem StarName.unique (h : StarName Z w o δ P r) (g : StarName Z w o δ P s) : r = s :=
  Z.1.eq_of_same_members r s (fun v => (h.2 v).trans (g.2 v).symm)

#print axioms name_exists
#print axioms StarName.unique
end UltimateL.Intro.WeakCollapse.Steel66.Symmetric
